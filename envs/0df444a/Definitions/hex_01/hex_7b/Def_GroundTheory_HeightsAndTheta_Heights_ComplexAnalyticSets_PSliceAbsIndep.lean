-- Prove2me | Definitions.hex_01.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceAbsIndep
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceAbsIndep
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:50:02.604122+00:00
-- url     : https://prove2.me/theorems/017b4790-a224-5703-aecc-afced75f05da
-- title:
--   PSlice Abs Indep
-- statement:
--   Definitions and structural lemmas for PSlice Abs Indep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceAbsIndep.lean

import Mathlib
import Definitions.hex_17.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceAbsIndep
import Definitions.hex_4f.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StConeSheetGramLintegral
import Definitions.hex_47.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_Statements
import Definitions.hex_db.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PConePolar
import Definitions.hex_9d.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PConeChartGram
import Definitions.hex_b9.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeSheetArea
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix Metric Set ComplexSets
open scoped ENNReal
noncomputable section
end
end GroundTheory.Heights₂.Heights


