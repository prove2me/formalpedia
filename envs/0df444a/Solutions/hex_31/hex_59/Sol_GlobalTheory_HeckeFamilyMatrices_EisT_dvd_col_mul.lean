-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.EisT.dvd_col_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:07:53.407635+00:00
-- url     : https://prove2.me/submissions/24f87e4e-eae2-4561-bcee-efa1eaf00bd8

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
import Definitions.hex_56.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitModularFormStatement
import Definitions.hex_25.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSlashValueAtInfty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane Filter Topology
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.EisT
open Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped Pointwise
namespace GlobalTheory.HeckeFamilyMatrices.EisT
theorem _root_.solution (n : ℤ) (C A : Matrix (Fin 2) (Fin 2) ℤ) (h : n ∣ A 0 0 ∧ n ∣ A 1 0) :
    n ∣ (C * A) 0 0 ∧ n ∣ (C * A) 1 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨dvd_add (h.1.mul_left _) (h.2.mul_left _), dvd_add (h.1.mul_left _) (h.2.mul_left _)⟩
end GlobalTheory.HeckeFamilyMatrices.EisT
