-- Prove2me | Definitions.hex_9d.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankEichlerShimuraCoboundariesOfGammaLe
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankEichlerShimuraCoboundariesOfGammaLe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T15:58:39.837512+00:00
-- url     : https://prove2.me/theorems/9d34e733-4956-5625-be45-c6aa00a1f262
-- title:
--   Finrank Eichler Shimura Coboundaries Of Gamma Le
-- statement:
--   Definitions and structural lemmas for Finrank Eichler Shimura Coboundaries Of Gamma Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinrankEichlerShimuraCoboundariesOfGammaLe.lean

import Mathlib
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
namespace GlobalTheory.HeckeFamilyMatrices.CobDim
def upU (M : ℕ) : SL(2, ℤ) := ⟨!![1, (M : ℤ); 0, 1], by simp [Matrix.det_fin_two]⟩
def loU (M : ℕ) : SL(2, ℤ) := ⟨!![1, 0; (M : ℤ), 1], by simp [Matrix.det_fin_two]⟩
end GlobalTheory.HeckeFamilyMatrices.CobDim


