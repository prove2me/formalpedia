-- Prove2me | solution 1 for norm_eval_boundaryParam_le_polynomialSupNorm_frontier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T12:54:40.514397+00:00
-- url     : https://prove2.me/submissions/a08e0f15-8c0d-47ba-89f2-5ec0656e2434

import Definitions.hex_ee.hex_68.Def_Operator_Crouzeix_ApproximationSupNorm
import Definitions.hex_1b.hex_7e.Def_Operator_Crouzeix_DoubleLayer
import Definitions.hex_8f.hex_f5.Def_Operator_Crouzeix_DoubleLayerIntegral
import Definitions.hex_af.hex_65.Def_Operator_Crouzeix_PositiveIntegral
import Definitions.hex_a4.hex_bb.Def_Operator_Crouzeix_ProductContour
import Definitions.hex_ed.hex_f2.Def_Operator_Crouzeix_SymmetrizedAuxiliary
import Definitions.hex_77.hex_98.Def_Operator_Crouzeix_SymmetrizedBound
import Definitions.hex_4f.hex_44.Def_Operator_Crouzeix_GeneralSymmetrized
import Theorems.hex_2a.hex_b7.Thm_SmoothJordanDomain_isCompact_frontier
import Theorems.hex_87.hex_37.Thm_bddAbove_norm_eval_image_of_isCompact
import Theorems.hex_35.hex_83.Thm_norm_eval_le_polynomialSupNorm


set_option autoImplicit false
open Complex MeasureTheory Set
open scoped InnerProductSpace Interval Real
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]
theorem _root_.solution
    (Omega : SmoothJordanDomain) (p : Polynomial ℂ) (t : ℝ) :
    ‖Polynomial.eval (Omega.boundaryParam t) p‖ ≤
      polynomialSupNorm p (frontier Omega.carrier) := by
  apply norm_eval_le_polynomialSupNorm p
  · exact bddAbove_norm_eval_image_of_isCompact p Omega.isCompact_frontier
  · rw [← Omega.boundaryParam_range]
    exact mem_range_self t
