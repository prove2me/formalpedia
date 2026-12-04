-- Prove2me | Definitions.hex_22.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeMultOneDecayOfLargeGapHypothesesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeMultOneDecayOfLargeGapHypothesesStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:12:26.41297+00:00
-- url     : https://prove2.me/theorems/22251c41-1a50-5a70-9b55-e81a902773a9
-- title:
--   Amplitude Mult One Decay Of Large Gap Hypotheses Statement
-- statement:
--   Definitions and structural lemmas for Amplitude Mult One Decay Of Large Gap Hypotheses Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeMultOneDecayOfLargeGapHypothesesStatement.lean

import Mathlib
import Definitions.hex_f5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeMultOneDecayOfLargeGapHypotheses
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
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


