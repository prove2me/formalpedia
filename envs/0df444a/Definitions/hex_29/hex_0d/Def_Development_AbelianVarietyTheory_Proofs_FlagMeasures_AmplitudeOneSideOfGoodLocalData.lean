-- Prove2me | Definitions.hex_29.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeOneSideOfGoodLocalData
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeOneSideOfGoodLocalData
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T04:03:55.922736+00:00
-- url     : https://prove2.me/theorems/290d393b-24ae-5ebf-b25b-46d6aacf7bc8
-- title:
--   Amplitude One Side Of Good Local Data
-- statement:
--   Definitions and structural lemmas for Amplitude One Side Of Good Local Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeOneSideOfGoodLocalData.lean

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_4a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivedActionDiscreteSeriesProperties
import Definitions.hex_1b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrechetContinuousContinuousOnOrbitHasDerivAt
import Definitions.hex_72.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentLebesgueMeasureIsHaarOnStatement
import Definitions.hex_78.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentEqLebesgueStatement
import Definitions.hex_d6.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HcTypeWIrreducibleAndSchurAverage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.AmpSides
open Filter Topology GlobalTheory.CWDeriv
variable {k r : ℕ}
end GlobalTheory.AmpSides


