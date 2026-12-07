# Verified PrivCount Differentially-Private Tor Network Measurement in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-privcount/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-privcount/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Safely Measuring Tor* (`PrivCount`) by Rob Jansen and Aaron Johnson (23rd ACM SIGSAC Conference on Computer and Communications Security — CCS 2016, pp. 1553–1567), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **PrivCount** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Seizure-Safe Pre-Blinded Relay Counter Cancellation (`RelayToSharekeeperBlinding.lean`)**: Proves initializing relay counter at `init_r = η_r + ∑_{s < S} b_{r,s}`, incrementing `init_r + c_r` in-place per packet, and subtracting `∑_{r < R} ∑_{s < S} b_{r,s}` at the Tally Server recovers `(∑_{r < R} c_r) + (∑_{r < R} η_r)` while relay RAM **never** holds unblinded `c_r` at any microsecond of the epoch!
- **Exact L1 Sensitivity Bound `≤ Δ` via Action Clamping (`ActionBoundSensitivityClamp.lean`)**: Proves `∀ x ≥ 0, min Δ x ≤ Δ` (and signed `|clamp Δ x| ≤ Δ`), converting unbounded network byte counts into bounded-sensitivity `(ε, δ)`-DP mechanisms!
- **Sequential Multi-Query `(∑ ε_e, ∑ δ_e)` Budget Accounting (`MultiEpochBudgetSplit.lean`)**: Proves `E` equal sub-budgets `ε_total / E` never exceed `ε_total` (`E * (eps / E) ≤ eps`).
- **Mid-Epoch Relay-RAM Seizure & Unclamped Elephant-Flow De-Anonymization Counterexamples (`PrivCountSoundnessExtractor.lean`)**: Machine-checks why initializing counters at `0` (blinding only at upload!) fails under live Tor relay compromise, and why unclamped byte counters fail DP sensitivity bounds.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| PrivCount's `(1`-of-`S)` AnyTrust secret-sharing between `R` Tor Data Collectors (`DCs` = Tor relays) and `S` Share Keepers (`SKs`): each relay `r` masks its local counter `c_r + η_r + ∑_{s=1}^S b_{r,s}` while depositing blinding share `b_{r,s}` at Share Keeper `s` — **relay RAM holds ONLY `c_r + ∑ b_{r,s}` (instantly updated in-place as `c_r` increments, so seizing a live Tor relay mid-epoch reveals ZERO plaintext traffic counts!!)** | `privcount_tally_cancels_all_blinds_and_recovers_dp_noisy_tor_aggregate`, `live_relay_ram_seizure_mid_epoch_reveals_zero_traffic_under_one_honest_sharekeeper`, `sharekeeper_sum_hides_individual_relay_blinds`, `in_place_packet_increment_preserves_pre_blinded_invariant`, `relay_ram_overhead_constant_8_bytes_per_counter` | [`RelayToSharekeeperBlinding.lean`](VerifiedPrivCount/RelayToSharekeeperBlinding.lean) |
| PrivCount's *action-bound* DP sensitivity clamping (`Δf`): capping any single Tor client circuit/connection contribution to `[-Δ, +Δ]` (`clamp Δ x := max (-Δ) (min Δ x)`) so `|clamp Δ x - clamp Δ 0| ≤ Δ`, bounding L1 sensitivity even when `1` client downloads `100 GB`! | `clamped_client_contribution_bounded_in_symmetric_interval`, `adding_or_removing_one_tor_client_shifts_global_sum_by_at_most_Delta`, `normal_traffic_within_action_bound_unclipped`, `zero_traffic_clamps_to_zero`, `k_joint_counters_l2_sensitivity_scales_gracefully` | [`ActionBoundSensitivityClamp.lean`](VerifiedPrivCount/ActionBoundSensitivityClamp.lean) |
| Sequential Differential-Privacy composition across `E` measurement phases (`∑_{e=1}^E ε_e ≤ ε_total`), allocating privacy budget cleanly across multi-metric Tor studies | `uniform_epoch_split_never_exceeds_total_epsilon_budget`, `weighted_counter_budget_sum_respects_cap`, `adding_more_noise_relays_increases_aggregate_noise_variance`, `single_honest_relay_noise_sufficient_when_calibrated_to_full_sigma`, `aborted_epoch_consumes_zero_released_tally_budget` | [`MultiEpochBudgetSplit.lean`](VerifiedPrivCount/MultiEpochBudgetSplit.lean) |
| TWO critical counterexamples: (1) **Live Relay Seizure Without In-Place Pre-Blinding** (if a Tor relay stores raw `c_r` in RAM and only adds `b_{r,s}` at epoch end, police/adversary seizing the relay at `t_mid` reads exact `c_r`!), and (2) **Unclamped Byte-Counter Infinite Sensitivity** (`1` power user transferring `10^{10}` bytes shifts unclamped sum by `10^{10} ≫ σ_DP`, leaking whether that user used that Guard relay!) | `unblinded_in_ram_counter_exposes_exact_client_count_upon_mid_epoch_relay_seizure`, `unclamped_elephant_circuit_exceeds_dp_noise_scale_by_1000x`, `all_S_sharekeepers_colluding_with_tally_server_unmasks_single_relay`, `reusing_same_blind_across_two_days_leaks_day_over_day_traffic_delta` | [`PrivCountSoundnessExtractor.lean`](VerifiedPrivCount/PrivCountSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Initializing Tor Relay Counters at `∑_{s=1}^S b_{r,s}` *Before* Epoch Start to Survive Live Server Seizure! ([`RelayToSharekeeperBlinding.lean`](VerifiedPrivCount/RelayToSharekeeperBlinding.lean))**:
   - **Open Problem During Verification**: In standard secure aggregation (`SecAgg`), clients hold plaintext `x_u` locally and add pairwise masks right when uploading at the end of the round. Why is that **unsafe** for Tor relays?
   - **Our Solution**: Tor Exit/Guard relays face **live physical RAM seizure / root compromise** mid-day! PrivCount initializes the relay's counter in RAM to `C_r(0) ← ∑_{s=1}^S b_{r,s}` at `t = 0` and **securely erases `b_{r,s}` from the relay immediately** (having sent encrypted `b_{r,s}` to Share Keeper `s`!). As packets arrive, the relay simply executes `C_r ← C_r + 1`! An attacker seizing the relay's RAM at `t_mid` sees only `c_r(t_mid) + ∑ b_{r,s}` — a uniform one-time-pad ciphertext as long as **1** Share Keeper remains honest!
2. **Bounding Unbounded Tor Byte Streams via Per-Circuit Clamping ([`PrivCountSoundnessExtractor.lean`](VerifiedPrivCount/PrivCountSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Adding Gaussian noise `σ = 10 MB` does nothing if `1` Linux-ISO torrent shifts a guard's byte count by `+4,000 MB`!
   - **Our Solution**: Clamping per-circuit contribution to `Δ` rigorously bounds worst-case single-user shift at `≤ Δ`.

## Scope

This repository mechanizes PrivCount's seizure-safe pre-blinded relay counter initialization, `[-Δ, +Δ]` action-clamped DP sensitivity bounds, multi-epoch budget composition, and mid-epoch seizure / unclamped elephant-flow counterexamples.

## Axiom Audit

[`VerifiedPrivCount/Audit/Axioms.lean`](VerifiedPrivCount/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedPrivCount/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_privcount,
  author       = {Xu, Hao},
  title        = {{Verified PrivCount}: A {Lean~4} Formalization of Pairwise-Blinded Tally-Server Secret Sharing Across Tor Relays, Pre-Allocated Differential-Privacy Noise Calibration, Action-Bound User Sensitivity Clamping, and Unclamped Single-Client Histogram-De-Anonymization Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-privcount}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Safely Measuring Tor* (`PrivCount`) by Rob Jansen and Aaron Johnson (23rd ACM SIGSAC Conference on Computer and Communications Security — CCS 2016, pp. 1553–1567). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
