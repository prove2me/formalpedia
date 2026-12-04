-- Prove2me | Definitions.hex_e7.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OpenCellAmplitudeNormEqConstDivDegreeLargeGapStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_OpenCellAmplitudeNormEqConstDivDegreeLargeGapStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T15:35:50.557857+00:00
-- url     : https://prove2.me/theorems/e7735116-024c-5c35-ba04-5680aa283156
-- title:
--   Open Cell Amplitude Norm Eq Const Div Degree Large Gap Statement
-- statement:
--   Definitions and structural lemmas for Open Cell Amplitude Norm Eq Const Div Degree Large Gap Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OpenCellAmplitudeNormEqConstDivDegreeLargeGapStatement.lean

import Mathlib
import Definitions.hex_c4.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OpenCellAmplitudeNormEqConstDivDegreeLargeGap
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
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
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal


