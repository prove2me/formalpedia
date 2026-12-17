-- Prove2me | solution 1 for GlobalTheory.PowCurv.goodM_curv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:06:46.986116+00:00
-- url     : https://prove2.me/submissions/51fdc392-b9e9-494b-b6e6-019b9c3d871e

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_d6.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarOperatorLocalCalculusComplexFormsStatement
import Definitions.hex_8b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCoefficientFormsClosedUnderOperationsStatement
import Definitions.hex_45.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureMatrixEvenFormsEntriesSmoothCoefficientStatement
import Definitions.hex_dc.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarCurvatureMatrixEvenFormsEqZeroStatement
import Definitions.hex_6c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureMatrixPowProductEntrySmoothDbarClosed
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_fa.hex_4a.Thm_GlobalTheory_T_curvatureMatrixEvenForms_entries_smooth_coefficients
import Theorems.hex_4f.hex_2c.Thm_GlobalTheory_T_dbar_curvatureMatrixEvenForms_eq_zero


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
variable {r : Type} [Fintype r] [DecidableEq r]
namespace GlobalTheory.PowCurv
theorem _root_.solution (G : V n → Matrix r r ℂ) (hG : MContDiffAt ∞ G v) (hd : IsUnit (G v).det) (i j : r) :
    Good n v (fun x => curvEv G x i j) := ⟨((GlobalTheory.T.curvatureMatrixEvenForms_entries_smooth_coefficients n r G v hG hd) i j).2, GlobalTheory.T.dbar_curvatureMatrixEvenForms_eq_zero n r G v hG hd i j⟩
end GlobalTheory.PowCurv
