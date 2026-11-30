-- Prove2me | solution 1 for BN.CP.Pair.IsCompletelyPositive.add_weightedLaplacian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:08:28.229374+00:00
-- url     : https://prove2.me/submissions/d209c557-d998-46e6-b744-185470d500f8

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
import Theorems.hex_ac.hex_08.Thm_BN_CP_Pair_mem_offDiagLt
import Theorems.hex_ef.hex_fc.Thm_BN_CP_Pair_weightedLaplacian_apply_of_lt
import Theorems.hex_eb.hex_28.Thm_BN_CP_Pair_isCompletelyPositive_add_sum_pairs
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false
variable [LinearOrder n]
namespace BN
namespace IsCompletelyPositive
theorem _root_.solution {C : Matrix n n ℝ}
    (hC : IsCompletelyPositive C) {ℓ : n → n → ℝ} (hℓ : ∀ i j, i < j → 0 ≤ ℓ i j)
    (hCL : ∀ i j, 0 ≤ (C + weightedLaplacian ℓ) i j) :
    IsCompletelyPositive (C + weightedLaplacian ℓ) := by
  refine isCompletelyPositive_add_sum_pairs hC ℓ offDiagLt (Finset.Subset.refl _) ?_ ?_
  · intro p hp
    exact hℓ p.1 p.2 (mem_offDiagLt.1 hp)
  · intro p hp
    have hpij : p.1 < p.2 := mem_offDiagLt.1 hp
    have hnn : 0 ≤ (C + weightedLaplacian ℓ) p.1 p.2 := hCL _ _
    have hL : weightedLaplacian ℓ p.1 p.2 = -ℓ p.1 p.2 :=
      weightedLaplacian_apply_of_lt ℓ hpij
    have : 0 ≤ C p.1 p.2 - ℓ p.1 p.2 := by
      simpa [Matrix.add_apply, hL] using hnn
    linarith
end IsCompletelyPositive
end BN
