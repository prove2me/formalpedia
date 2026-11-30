-- Prove2me | Definitions.hex_a5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPlaceStdParamIsParam
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPlaceStdParamIsParam
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T03:29:48.117685+00:00
-- url     : https://prove2.me/theorems/a546dc74-f466-566b-bd51-f0f429871a63
-- title:
--   Real Place Std Param Is Param
-- statement:
--   Definitions and structural lemmas for Real Place Std Param Is Param, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealPlaceStdParamIsParam.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_96.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyGrpData
import Definitions.hex_a5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyFockModelOfUnitaryPairCoversStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
namespace GlobalTheory
def realPlaceStdParam (p q : ℕ) : Ix p q → ℚ :=
  Sum.elim (fun i => -((i : ℕ) : ℚ)) (fun j => -(((p + j : ℕ)) : ℚ))
end GlobalTheory


