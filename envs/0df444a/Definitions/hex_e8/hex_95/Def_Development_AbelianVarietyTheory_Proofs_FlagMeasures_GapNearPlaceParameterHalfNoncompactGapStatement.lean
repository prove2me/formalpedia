-- Prove2me | Definitions.hex_e8.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GapNearPlaceParameterHalfNoncompactGapStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_GapNearPlaceParameterHalfNoncompactGapStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T01:53:08.432605+00:00
-- url     : https://prove2.me/theorems/e895407e-b284-55d5-a8d7-050b1616f939
-- title:
--   Gap Near Place Parameter Half Noncompact Gap Statement
-- statement:
--   Definitions and structural lemmas for Gap Near Place Parameter Half Noncompact Gap Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GapNearPlaceParameterHalfNoncompactGapStatement.lean

import Mathlib
import Definitions.hex_87.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GapNearPlaceParameterHalfNoncompactGap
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


