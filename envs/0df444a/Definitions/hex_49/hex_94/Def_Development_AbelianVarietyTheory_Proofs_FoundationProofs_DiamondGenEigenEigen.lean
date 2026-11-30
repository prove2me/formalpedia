-- Prove2me | Definitions.hex_49.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondGenEigenEigen
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondGenEigenEigen
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T15:55:56.054811+00:00
-- url     : https://prove2.me/theorems/499405e7-073d-5490-ad97-1c87acaf623f
-- title:
--   Diamond Gen Eigen Eigen
-- statement:
--   Definitions and structural lemmas for Diamond Gen Eigen Eigen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DiamondGenEigenEigen.lean

import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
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
namespace GlobalTheory.HeckeFamilyMatrices.SsD
noncomputable def slashEnd (k : ℤ) (σ : SL(2, ℤ)) : Module.End ℂ (ℍ → ℂ) where
  toFun F := F ∣[k] σ
  map_add' F G := SlashAction.add_slash _ _ _ _
  map_smul' c F := by simp [ModularForm.SL_smul_slash]
end GlobalTheory.HeckeFamilyMatrices.SsD
namespace GlobalTheory.HeckeFamilyMatrices
end GlobalTheory.HeckeFamilyMatrices


