-- Prove2me | Definitions.hex_24.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FormalDegreeRatioEqHarishChandraRatioLargeGapStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_FormalDegreeRatioEqHarishChandraRatioLargeGapStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:34:37.458775+00:00
-- url     : https://prove2.me/theorems/242624c4-1184-55a5-ae06-37bd9132d35c
-- title:
--   Formal Degree Ratio Eq Harish Chandra Ratio Large Gap Statement
-- statement:
--   Definitions and structural lemmas for Formal Degree Ratio Eq Harish Chandra Ratio Large Gap Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FormalDegreeRatioEqHarishChandraRatioLargeGapStatement.lean

import Mathlib
import Definitions.hex_61.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FormalDegreeRatioEqHarishChandraRatioLargeGap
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


