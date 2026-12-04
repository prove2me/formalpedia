-- Prove2me | Definitions.hex_28.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyIntegrableExtChar
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyIntegrableExtChar
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T16:11:45.030936+00:00
-- url     : https://prove2.me/theorems/287db2c7-ddd7-5053-a660-0da32d2950c7
-- title:
--   Locally Integrable Ext Char
-- statement:
--   Definitions and structural lemmas for Locally Integrable Ext Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LocallyIntegrableExtChar.lean

import Mathlib
import Definitions.hex_aa.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetUnitScalarMul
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
attribute [local instance] GlobalTheory.SqIntSU.circleBorelMS GlobalTheory.SqIntSU.circleBorelSpace GlobalTheory.SqIntSU.circleHaar_isHaar
  GlobalTheory.SqIntSU.circleHaar_finite GlobalTheory.SqIntSU.locallyCompact_special GlobalTheory.SqIntSU.secondCountable_special
  GlobalTheory.SqIntSU.sigmaCompact_special
end GlobalTheory.ExtChar


