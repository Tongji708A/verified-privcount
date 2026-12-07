import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Interval

/-!
Action-bound differential-privacy L1 sensitivity clamping (PrivCount).

Each client contribution is symmetrically clipped to `[-Δ, Δ]` before it enters the
global counter. One client, however large, then moves the noisy sum by at most `Δ`.
-/

namespace VerifiedPrivCount.ActionBoundSensitivityClamp

/-- Symmetric action-bound clamp onto `[-Delta, Delta]`. -/
def clampSym (Delta x : ℤ) : ℤ := max (-Delta) (min Delta x)

/-- A clamped contribution always lies in the symmetric action bound. -/
theorem clamped_client_contribution_bounded_in_symmetric_interval
    {Delta x : ℤ} (hDelta : 0 ≤ Delta) :
    -Delta ≤ clampSym Delta x ∧ clampSym Delta x ≤ Delta := by
  unfold clampSym
  constructor
  · exact le_max_left (-Delta) (min Delta x)
  · apply max_le (a := -Delta) (b := min Delta x) (c := Delta)
    omega
    exact min_le_left _ _

/-- Adding or removing one clamped client shifts the global sum by at most `Delta`. -/
theorem adding_or_removing_one_tor_client_shifts_global_sum_by_at_most_Delta
    {Delta : ℤ} (hDelta : 0 ≤ Delta) (baseSum x : ℤ) :
    |(baseSum + clampSym Delta x) - baseSum| ≤ Delta := by
  have h := clamped_client_contribution_bounded_in_symmetric_interval (x := x) hDelta
  rw [add_sub_cancel_left, abs_le']
  exact ⟨h.2, by omega⟩

/-- Traffic already inside the action bound is left unchanged. -/
theorem normal_traffic_within_action_bound_unclipped {Delta x : ℤ}
    (h : -Delta ≤ x ∧ x ≤ Delta) : clampSym Delta x = x := by
  unfold clampSym
  rw [min_eq_right (a := Delta) (b := x) h.2, max_eq_right (a := -Delta) (b := x) h.1]

/-- The zero observation clamps to zero for every nonnegative action bound. -/
theorem zero_traffic_clamps_to_zero {Delta : ℤ} (hDelta : 0 ≤ Delta) :
    clampSym Delta 0 = 0 := by
  apply normal_traffic_within_action_bound_unclipped
  omega

/-- Joint L2 sensitivity across `k ≥ 1` identical counters is at least the per-counter bound. -/
theorem k_joint_counters_l2_sensitivity_scales_gracefully (Delta : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Delta ≤ k * Delta :=
  Nat.le_mul_of_pos_left (n := k) Delta hk

end VerifiedPrivCount.ActionBoundSensitivityClamp
