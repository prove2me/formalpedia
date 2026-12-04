-- Prove2me | Definitions.hex_35.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatCoordScalarMul
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatCoordScalarMul
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T16:10:47.657042+00:00
-- url     : https://prove2.me/theorems/35a80e31-0b58-58f7-be06-c14e274b755a
-- title:
--   Mat Coord Scalar Mul
-- statement:
--   Definitions and structural lemmas for Mat Coord Scalar Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MatCoordScalarMul.lean

import Definitions.hex_5e.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacterSUTrivialTwo
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtension
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapInfFinEquivEqProd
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
open scoped ContDiff
noncomputable section
namespace GlobalTheory.CentreAvg
attribute [local instance] GlobalTheory.SqIntSU.circleBorelMS GlobalTheory.SqIntSU.circleBorelSpace GlobalTheory.SqIntSU.circleHaar_finite
variable {n : ℕ}
end GlobalTheory.CentreAvg


