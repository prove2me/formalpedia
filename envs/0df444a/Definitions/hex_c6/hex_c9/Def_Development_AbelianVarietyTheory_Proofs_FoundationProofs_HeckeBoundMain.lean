-- Prove2me | Definitions.hex_c6.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeBoundMain
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeBoundMain
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T11:32:39.574336+00:00
-- url     : https://prove2.me/theorems/c6c99d5e-96d8-5593-9ba7-a282e667194a
-- title:
--   Hecke Bound Main
-- statement:
--   Definitions and structural lemmas for Hecke Bound Main, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeBoundMain.lean

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_13.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_NewformTwistNorms_NewformNormCoeffPrimeLeOfNotDvdLevel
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
noncomputable section
namespace GlobalTheory.HeckeFamilyMatrices
end GlobalTheory.HeckeFamilyMatrices


