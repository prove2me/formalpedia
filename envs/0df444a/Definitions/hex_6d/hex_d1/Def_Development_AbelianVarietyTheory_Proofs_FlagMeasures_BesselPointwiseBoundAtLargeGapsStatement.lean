-- Prove2me | Definitions.hex_6d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselPointwiseBoundAtLargeGapsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselPointwiseBoundAtLargeGapsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:57:57.605928+00:00
-- url     : https://prove2.me/theorems/6dd10477-0652-5129-9ce0-f3bb5e7f3926
-- title:
--   Bessel Pointwise Bound At Large Gaps Statement
-- statement:
--   Definitions and structural lemmas for Bessel Pointwise Bound At Large Gaps Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselPointwiseBoundAtLargeGapsStatement.lean

import Mathlib
import Definitions.hex_51.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselPointwiseBoundAtLargeGaps
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_7a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ThresholdProductsBounded
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BpJoin Formalism.FourierDecayAlt Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.QuantumDeterminants GlobalTheory.ThA


