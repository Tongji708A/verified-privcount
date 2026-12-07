import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
PrivCount soundness counterexamples (Jansen & Johnson, ACM CCS 2016).

Delayed end-of-epoch blinding leaves the live Tor relay counter in the clear, so a
mid-epoch seizure reads the exact client count. An unclamped byte counter lets one
elephant download move the tally far beyond the differential-privacy noise scale.
-/

namespace VerifiedPrivCount.PrivCountSoundnessExtractor

/-- RAM word observed if police seize a Tor Guard at mid-epoch.
`preBlinded = false` is the naive scheme that blinds only at epoch end. -/
def ramAtMidEpoch (preBlinded : Bool) (c_mid blindSum : ℤ) : ℤ :=
  if preBlinded then c_mid + blindSum else c_mid

/-- Symmetric action-bound clamp onto `[-Delta, Delta]`. -/
def clampSym (Delta x : ℤ) : ℤ := max (-Delta) (min Delta x)

/-- Seizing an unblinded Guard at 12:00 distinguishes one live dissident circuit from none.
With `preBlinded = true` the same count is hidden inside `1 + 849201 = 849202`. -/
theorem unblinded_in_ram_counter_exposes_exact_client_count_upon_mid_epoch_relay_seizure :
    ramAtMidEpoch false 1 849201 = 1 ∧
      ramAtMidEpoch false 0 849201 = 0 ∧
        (1 : ℤ) ≠ 0 ∧
          ramAtMidEpoch true 1 849201 = 849202 := by
  decide

/-- One 10 GB download (`10000` MB) exceeds `100` times a `sigma = 10` MB noise scale.
`clampSym 10` caps that same download at one action bound. -/
theorem unclamped_elephant_circuit_exceeds_dp_noise_scale_by_1000x :
    (10000 : ℤ) > 100 * 10 ∧
      clampSym 10 10000 = max (-10 : ℤ) (min 10 10000) ∧
        max (-10 : ℤ) (min 10 10000) = 10 := by
  decide

/-- Every share keeper colluding with the tally server cancels the blinds and recovers `c`.
This is PrivCount's explicit 1-of-S AnyTrust assumption. -/
theorem all_S_sharekeepers_colluding_with_tally_server_unmasks_single_relay (c b1 b2 : ℤ) :
    ((c + b1 + b2) - (b1 + b2) : ℤ) = c := by
  ring

/-- Reusing one blind on Monday and Tuesday leaks the day-over-day traffic delta. -/
theorem reusing_same_blind_across_two_days_leaks_day_over_day_traffic_delta
    (c_tue c_mon b : ℤ) :
    ((c_tue + b) - (c_mon + b) : ℤ) = c_tue - c_mon := by
  ring

end VerifiedPrivCount.PrivCountSoundnessExtractor
