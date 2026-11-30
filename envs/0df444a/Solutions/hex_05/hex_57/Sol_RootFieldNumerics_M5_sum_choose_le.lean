-- Prove2me | solution 1 for RootFieldNumerics.M5.sum_choose_le
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T12:20:14.105608+00:00
-- url     : https://prove2.me/submissions/4dbb2ec9-b277-45ae-8270-950c95282fcd

import Definitions.hex_f6.hex_38.Def_Development_WeilBound_CoreStatements_FlagImmersions_RrCoeffSucc
import Definitions.hex_70.hex_ce.Def_Development_WeilBound_CoreStatements_FlagImmersions_SumChooseLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open RootFieldNumerics RootFieldNumerics.M5
variable {N : ℕ}

theorem solution (M n : ℕ) : ∑ i ∈ Finset.range M, n.choose i ≤ 2 ^ n := by
  calc ∑ i ∈ Finset.range M, n.choose i ≤ ∑ i ∈ Finset.range (M + (n + 1)), n.choose i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    _ = ∑ i ∈ Finset.range (n + 1 + M), n.choose i := by rw [add_comm M]
    _ = 2 ^ n := by
      rw [Finset.sum_range_add, Nat.sum_range_choose]
      rw [Finset.sum_eq_zero (fun i _ => Nat.choose_eq_zero_of_lt (by omega))]
      simp
