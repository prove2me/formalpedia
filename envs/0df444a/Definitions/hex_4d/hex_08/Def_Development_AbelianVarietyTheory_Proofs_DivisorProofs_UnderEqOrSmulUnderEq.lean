-- Prove2me | Definitions.hex_4d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderEqOrSmulUnderEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderEqOrSmulUnderEq
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T07:51:06.738424+00:00
-- url     : https://prove2.me/theorems/4d087551-a87f-5b1b-894b-351e06d2b675
-- title:
--   Under Eq Or Smul Under Eq
-- statement:
--   Definitions and structural lemmas for Under Eq Or Smul Under Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnderEqOrSmulUnderEq.lean

import Mathlib
import Definitions.hex_22.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeTie
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain
open scoped Pointwise
namespace GlobalTheory.ConjOverQuad
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.ConjOverQuad


