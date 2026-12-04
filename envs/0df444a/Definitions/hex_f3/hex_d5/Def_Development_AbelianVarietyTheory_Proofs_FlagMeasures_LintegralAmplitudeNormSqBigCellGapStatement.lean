-- Prove2me | Definitions.hex_f3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralAmplitudeNormSqBigCellGapStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralAmplitudeNormSqBigCellGapStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:55:20.334207+00:00
-- url     : https://prove2.me/theorems/f3d53a3f-9c4b-52fd-99e6-c892b11d2bd7
-- title:
--   Lintegral Amplitude Norm Sq Big Cell Gap Statement
-- statement:
--   Definitions and structural lemmas for Lintegral Amplitude Norm Sq Big Cell Gap Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralAmplitudeNormSqBigCellGapStatement.lean

import Mathlib
import Definitions.hex_47.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralAmplitudeNormSqBigCellGap
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal


