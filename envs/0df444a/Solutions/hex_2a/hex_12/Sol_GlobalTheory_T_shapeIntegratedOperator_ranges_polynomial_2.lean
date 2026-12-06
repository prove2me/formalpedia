-- Prove2me | solution 2 for GlobalTheory.T.shapeIntegratedOperator_ranges_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:01:43.357963+00:00
-- url     : https://prove2.me/submissions/e14cefc7-4b98-4d0d-a360-d7a795134dd7

import Mathlib
import Definitions.hex_25.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeIntegratedOperatorRangesPolynomial
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_08.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeIntegratedOperatorRangesPolynomialStatement
import Theorems.hex_76.hex_9f.Thm_GlobalTheory_PsCo_Pc3_rangeShape


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.PsCo.Pc3.RangeShape := by
  first | exact @GlobalTheory.PsCo.Pc3.rangeShape | exact GlobalTheory.PsCo.Pc3.rangeShape | (intros; apply GlobalTheory.PsCo.Pc3.rangeShape <;> assumption)
end _root_.GlobalTheory.T
