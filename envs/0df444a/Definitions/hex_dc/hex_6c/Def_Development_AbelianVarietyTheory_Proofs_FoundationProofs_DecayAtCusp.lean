-- Prove2me | Definitions.hex_dc.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DecayAtCusp
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_DecayAtCusp
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T16:37:59.137553+00:00
-- url     : https://prove2.me/theorems/dc6c56b0-6299-5c2c-8c85-31f96081b7cd
-- title:
--   Decay At Cusp
-- statement:
--   Definitions and structural lemmas for Decay At Cusp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DecayAtCusp.lean

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_d8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PolyDegreeSlashActionRightActionPropertiesStatement
import Definitions.hex_86.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormEvalSmulMulImRpowPolyDegreeSlashStatement
import Definitions.hex_c2.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormSlashHoloDecayStatement
import Definitions.hex_79.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerPeriodPolynomialLimitAtCuspStatement
import Definitions.hex_dd.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LimitPolyOfPeriodicSlashFamilyConstStatement
import Definitions.hex_50.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalDiagPolyValuedInvariantTranslationTZpowMulStatement
import Definitions.hex_6d.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StripEvalPolynomialDecayMulImRpowStatement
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
namespace GlobalTheory.HeckeFamilyMatrices.Decay
end GlobalTheory.HeckeFamilyMatrices.Decay


