-- Prove2me | solution 2 for GlobalTheory.HeckeFamilyMatrices.HkC.matm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:14:37.290481+00:00
-- url     : https://prove2.me/submissions/ecd22281-8d96-4a2d-b043-cd2a6a7bb74f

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
theorem solution (a b : Γ) : mat ↑(a * b) = mat ↑a * mat ↑b := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
