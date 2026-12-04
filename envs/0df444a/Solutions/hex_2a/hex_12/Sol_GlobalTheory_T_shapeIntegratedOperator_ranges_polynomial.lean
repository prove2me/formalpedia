-- Prove2me | solution 1 for GlobalTheory.T.shapeIntegratedOperator_ranges_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T17:13:22.271564+00:00
-- url     : https://prove2.me/submissions/8b72d756-81fb-4537-96f1-ea429d0f5ecd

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
theorem solution : GlobalTheory.PsCo.Pc3.RangeShape := by
  exact GlobalTheory.PsCo.Pc3.rangeShape
