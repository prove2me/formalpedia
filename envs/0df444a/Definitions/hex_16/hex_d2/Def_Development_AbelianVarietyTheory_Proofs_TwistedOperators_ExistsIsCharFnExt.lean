-- Prove2me | Definitions.hex_16.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCharFnExt
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCharFnExt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T16:34:56.176563+00:00
-- url     : https://prove2.me/theorems/16d2bc9f-4f8c-5719-803e-917a1887c7d1
-- title:
--   Exists Is Char Fn Ext
-- statement:
--   Definitions and structural lemmas for Exists Is Char Fn Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIsCharFnExt.lean

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacterSUTrivialTwo
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtension
import Definitions.hex_9d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UjMatScalarMul
import Definitions.hex_35.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatCoordScalarMul
import Definitions.hex_aa.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetUnitScalarMul
import Definitions.hex_95.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AvgCharEqOfExt
import Definitions.hex_b6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousAtDetRootOne
import Definitions.hex_10.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AestronglyMeasurableExtChar
import Definitions.hex_28.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyIntegrableExtChar
import Definitions.hex_16.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyIntegrableSnd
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
noncomputable section
namespace GlobalTheory.ExtChar
end GlobalTheory.ExtChar


