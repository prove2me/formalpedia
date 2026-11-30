-- Prove2me | Definitions.hex_11.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOneOfInfOfVal
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOneOfInfOfVal
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T09:12:34.450688+00:00
-- url     : https://prove2.me/theorems/116f4748-7999-55ba-96ff-1f38b16846c4
-- title:
--   Eq One Of Inf Of Val
-- statement:
--   Definitions and structural lemmas for Eq One Of Inf Of Val, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqOneOfInfOfVal.lean

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain NumberField.mixedEmbedding Classical
open scoped ContDiff
open Formalism.L2.Host (HChar)
namespace GlobalTheory.HeckeUnrTrivial
end GlobalTheory.HeckeUnrTrivial


