-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.HkC.cancel_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:10:01.696341+00:00
-- url     : https://prove2.me/submissions/ef3ea8a6-ae55-4671-82f8-fd2b52dbe5a2

import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_44.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorOnCocycleMapsCocycleCoboundaryConj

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
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.HkC
variable {Γ : Subgroup SL(2, ℤ)} {α : Matrix (Fin 2) (Fin 2) ℤ} {ι : Type} {δ : ι → Matrix (Fin 2) (Fin 2) ℤ}
namespace GlobalTheory.HeckeFamilyMatrices.HkC
theorem _root_.solution {M N D : Matrix (Fin 2) (Fin 2) ℤ} (hD : D.det ≠ 0) (h : M * D = N * D) : M = N := by
  have h2 : M * (D * D.adjugate) = N * (D * D.adjugate) := by rw [← mul_assoc, h, mul_assoc]
  rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_smul, mul_one, mul_one] at h2
  exact smul_right_injective _ hD h2
end GlobalTheory.HeckeFamilyMatrices.HkC
