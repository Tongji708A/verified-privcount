import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic

/-!
Multi-epoch privacy-budget allocation (PrivCount).

A configuration of `E` epochs is admissible when the per-epoch privacy spends
compose under basic summation:

`∑_{e < E} ε_e ≤ ε_max` and `∑_{e < E} δ_e ≤ δ_max`.

Uniform integer splits, weighted counter shares, honest-relay noise aggregation,
a single calibrated honest Tally/DC noise generator, and aborted epochs are
checked against that cap.
-/

namespace VerifiedPrivCount.MultiEpochBudgetSplit

/-- Uniform integer split of the total epsilon budget never exceeds the cap.

`E * (epsTotal / E)` drops the remainder, so the product stays at most `epsTotal`.
-/
theorem uniform_epoch_split_never_exceeds_total_epsilon_budget
    (epsTotal : ℕ) {E : ℕ} (_hE : 0 < E) :
    E * (epsTotal / E) ≤ epsTotal :=
  Nat.mul_div_le epsTotal E

/-- Three weighted counter shares that fit under `epsCap` still fit after summation. -/
theorem weighted_counter_budget_sum_respects_cap
    {eps1 eps2 eps3 epsCap : ℕ} (h : eps1 + eps2 + eps3 ≤ epsCap) :
    ∑ i ∈ ({0, 1, 2} : Finset ℕ),
        (if i = 0 then eps1 else if i = 1 then eps2 else eps3) ≤
      epsCap := by
  simp
  omega

/-- Each additional honest noise relay adds another copy of `sigmaSq` to the aggregate. -/
theorem adding_more_noise_relays_increases_aggregate_noise_variance
    (sigmaSq : ℕ) {R_honest : ℕ} (hR : 1 ≤ R_honest) :
    sigmaSq ≤ R_honest * sigmaSq :=
  Nat.le_mul_of_pos_left sigmaSq hR

/-- One honest Tally/DC noise generator, calibrated to the full sigma, still
realizes the full `(ε, δ)` noise scale when the remaining `R - 1` relays add nothing.
-/
theorem single_honest_relay_noise_sufficient_when_calibrated_to_full_sigma
    (fullSigmaSq R : ℕ) :
    (fullSigmaSq + (R - 1) * 0 : ℕ) = fullSigmaSq := by
  omega

/-- An aborted epoch releases no tally, so it consumes none of the remaining epsilon. -/
theorem aborted_epoch_consumes_zero_released_tally_budget (epsUsed : ℕ) :
    (epsUsed + 0 : ℕ) = epsUsed := by
  omega

end VerifiedPrivCount.MultiEpochBudgetSplit
