-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.Par.lam_slP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:21:28.306619+00:00
-- url     : https://prove2.me/submissions/983de3fd-bd4a-4835-a249-4d6f43eb360c

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_89.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerPeriodCocycleMemCocyclesAndEqStatement
import Definitions.hex_dc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromISlashChangeOfVariablesStatement
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspidalOfEichlerPeriodSubConjMemCoboundaries
import Theorems.hex_3a.hex_c4.Thm_GlobalTheory_HeckeFamilyMatrices_Par_lam_apply
import Theorems.hex_67.hex_f3.Thm_GlobalTheory_HeckeFamilyMatrices_Par_lam_mul
import Theorems.hex_09.hex_f4.Thm_GlobalTheory_HeckeFamilyMatrices_Par_natDegree_lin_pow
import Theorems.hex_a6.hex_d3.Thm_GlobalTheory_HeckeFamilyMatrices_Par_lam_lin_pow
import Theorems.hex_8f.hex_b3.Thm_GlobalTheory_HeckeFamilyMatrices_Par_polySlash_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.Par
namespace GlobalTheory.HeckeFamilyMatrices.Par
theorem _root_.solution (w : ℕ) (g : Matrix (Fin 2) (Fin 2) ℤ) (x y : ℂ) (p : ℂ[X]) :
    lam w x y (slP w g p) =
      lam w ((g 0 0 : ℤ) * x + (g 0 1 : ℤ) * y) ((g 1 0 : ℤ) * x + (g 1 1 : ℤ) * y) p := by
  rw [polySlash_sum, map_sum, lam_apply w _ _ p]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_smul, smul_eq_mul]
  congr 1
  have := lam_mul i (w - i) x y _ _ (natDegree_lin_pow ((g 0 0 : ℤ) : ℂ) ((g 0 1 : ℤ) : ℂ) i)
    (natDegree_lin_pow ((g 1 0 : ℤ) : ℂ) ((g 1 1 : ℤ) : ℂ) (w - i))
  rw [Nat.add_sub_cancel' hi', lam_lin_pow, lam_lin_pow] at this
  exact this
end GlobalTheory.HeckeFamilyMatrices.Par
