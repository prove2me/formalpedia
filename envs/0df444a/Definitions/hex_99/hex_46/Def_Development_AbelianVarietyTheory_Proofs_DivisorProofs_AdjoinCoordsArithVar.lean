-- Prove2me | Definitions.hex_99.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinCoordsArithVar
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinCoordsArithVar
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T16:08:50.615326+00:00
-- url     : https://prove2.me/theorems/9946bdda-989a-5df7-a1a4-380a06eeb841
-- title:
--   Adjoin Coords Arith Var
-- statement:
--   Definitions and structural lemmas for Adjoin Coords Arith Var, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjoinCoordsArithVar.lean

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_85.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedVirtualCharacterNormOneSupportStatement
import Definitions.hex_59.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraInductionGLIsTwistedClassFunStatement
import Definitions.hex_52.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterGLIsCharacterNormOneOfRegularStatement
import Definitions.hex_d7.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCharacterHarishChandraProductCuspidalGLOfRegulStatement
import Definitions.hex_91.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniLiftClassFunctionIsometryStatement
import Definitions.hex_0c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVirtualCharacterShintaniPsiLiftStatement
import Definitions.hex_48.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLDegRegStatement
import Definitions.hex_4b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraProductShintaniLiftGaloisStatement
import Definitions.hex_20.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalGaloisPairingEqPmOnePrimeDegreeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
namespace GlobalTheory.Shin
end GlobalTheory.Shin


