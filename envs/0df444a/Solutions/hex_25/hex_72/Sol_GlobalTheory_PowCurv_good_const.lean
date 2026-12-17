-- Prove2me | solution 1 for GlobalTheory.PowCurv.good_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:16:22.442946+00:00
-- url     : https://prove2.me/submissions/8dd9785b-f467-40c8-888e-636d3f2be914

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_d6.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarOperatorLocalCalculusComplexFormsStatement
import Definitions.hex_8b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCoefficientFormsClosedUnderOperationsStatement
import Definitions.hex_45.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureMatrixEvenFormsEntriesSmoothCoefficientStatement
import Definitions.hex_dc.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarCurvatureMatrixEvenFormsEqZeroStatement
import Definitions.hex_6c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureMatrixPowProductEntrySmoothDbarClosed
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_0a.hex_9d.Thm_GlobalTheory_T_dbar_operator_local_calculus_complex_forms
import Theorems.hex_11.hex_a7.Thm_GlobalTheory_T_smooth_coefficient_forms_closed_under_operations
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc
open scoped Matrix ContDiff ComplexOrder
open GlobalTheory GlobalTheory.PowCurv
variable {n : ℕ} {v : V n}
namespace GlobalTheory.PowCurv
theorem _root_.solution (c : Ev n) : Good n v (fun _ => c) := by
  refine ⟨fun S => (GlobalTheory.T.smooth_coefficient_forms_closed_under_operations n v).1 (c : Alt n) S, ?_⟩
  exact (GlobalTheory.T.dbar_operator_local_calculus_complex_forms n v).2.2.2.1 (c : Alt n)
end GlobalTheory.PowCurv
