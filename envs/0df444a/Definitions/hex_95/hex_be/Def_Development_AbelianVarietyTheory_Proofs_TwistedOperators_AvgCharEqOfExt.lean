-- Prove2me | Definitions.hex_95.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AvgCharEqOfExt
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_AvgCharEqOfExt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T16:22:04.806155+00:00
-- url     : https://prove2.me/theorems/95be2df5-1dcb-5ee3-baea-1098a629134a
-- title:
--   Avg Char Eq Of Ext
-- statement:
--   Definitions and structural lemmas for Avg Char Eq Of Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AvgCharEqOfExt.lean

import Definitions.hex_aa.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetUnitScalarMul
import Definitions.hex_64.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeparableCharpolyConstSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.OpTrace GlobalTheory.HCChar GlobalTheory.SUChar
open GlobalTheory.Orb (ujMat ujRep CcMat IsCharFn IsRegSS)
open GlobalTheory.DSSU (SUJ SUset Ext)
open GlobalTheory.SqIntSU (scalarMul circleHaar)
namespace GlobalTheory.ExtChar
end GlobalTheory.ExtChar


