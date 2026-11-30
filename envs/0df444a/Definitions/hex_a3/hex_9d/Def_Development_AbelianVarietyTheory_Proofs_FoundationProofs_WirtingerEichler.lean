-- Prove2me | Definitions.hex_a3.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WirtingerEichler
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_WirtingerEichler
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T16:07:43.147024+00:00
-- url     : https://prove2.me/theorems/a39dc0b4-7e7b-58fa-94ad-ad5e975569e8
-- title:
--   Wirtinger Eichler
-- statement:
--   Definitions and structural lemmas for Wirtinger Eichler, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WirtingerEichler.lean

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_07.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromISlashChangeOfVariables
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
namespace GlobalTheory.EichlerDbar
def P (s : ℂ) (G : ℂ → ℂ) (d : ℂ) : Prop :=
  ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt G L s ∧ L Complex.I - Complex.I * L 1 = d
end GlobalTheory.EichlerDbar


