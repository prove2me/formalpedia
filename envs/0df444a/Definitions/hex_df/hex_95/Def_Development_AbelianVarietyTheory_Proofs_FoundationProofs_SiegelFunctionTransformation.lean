-- Prove2me | Definitions.hex_df.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionTransformation
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionTransformation
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:37:13.399331+00:00
-- url     : https://prove2.me/theorems/df950cb3-6fcb-401e-a757-8d341aa8f43f
-- title:
--   Siegel Function Transformation
-- statement:
--   Definitions and structural lemmas for Siegel Function Transformation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelFunctionTransformation.lean

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_9a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitModularSSmulStatement
import Definitions.hex_6b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitModularGroupTSmulStatement
import Definitions.hex_57.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdmissibleOfSl2ActionStatement
import Definitions.hex_a1.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularLawOfSAndTStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam
namespace GlobalTheory.Sieg
end GlobalTheory.Sieg


