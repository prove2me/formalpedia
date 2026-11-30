-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.SlashAction.polySlash_matrix_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:08:20.647826+00:00
-- url     : https://prove2.me/submissions/e2353b2a-2d42-4b9a-b3e6-908d27009cf7

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_44.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorOnCocycleMapsCocycleCoboundaryConj
import Definitions.hex_e1.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PolyDegreeSlashActionMatrixMul
import Theorems.hex_46.hex_08.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_mem_degLT_iff
import Theorems.hex_44.hex_18.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_polySlash_comp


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
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.SlashAction
namespace GlobalTheory.HeckeFamilyMatrices.SlashAction
theorem _root_.solution : ∀ (w : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℤ) (p : ℂ[X]), p ∈ degreeLT ℂ (w + 1) →
    slP w (A * B) p = slP w B (slP w A p) :=
  fun w A B p hp => (GlobalTheory.HeckeFamilyMatrices.HkC.polySlash_comp w A B p (GlobalTheory.HeckeFamilyMatrices.HkC.mem_degLT_iff.1 hp)).symm
end GlobalTheory.HeckeFamilyMatrices.SlashAction
