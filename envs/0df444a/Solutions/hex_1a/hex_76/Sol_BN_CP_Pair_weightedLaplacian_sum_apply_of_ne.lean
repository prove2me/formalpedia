-- Prove2me | solution 1 for BN.CP.Pair.weightedLaplacian_sum_apply_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:58:24.203198+00:00
-- url     : https://prove2.me/submissions/6ea30109-b952-46f5-a45f-86c562e538c4

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
import Theorems.hex_9d.hex_a6.Thm_BN_CP_Pair_vecMulVec_sub_single_offDiag
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false
variable [LinearOrder n]
namespace BN
theorem _root_.solution (s : Finset (n × n)) (hs : s ⊆ offDiagLt)
    (ℓ : n → n → ℝ) {i j : n} (hij : i ≠ j)
    (hmiss : ∀ p ∈ s, ({p.1, p.2} : Set n) ≠ {i, j}) :
    (∑ p ∈ s, ℓ p.1 p.2 • vecMulVec (e p.1 - e p.2) (e p.1 - e p.2)) i j = 0 := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hpq : p.1 ≠ p.2 :=
    (Finset.mem_offDiag.mp (Finset.mem_filter.mp (hs hp)).1).2.2
  simp [vecMulVec_sub_single_offDiag hpq hij (hmiss p hp)]
end BN
