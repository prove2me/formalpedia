-- Prove2me | solution 1 for GlobalTheory.T.chernCurvature_lowerTriangular_positive_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:50:22.555178+00:00
-- url     : https://prove2.me/submissions/cfb8c74f-efc4-4f5b-8560-a292bfa7c093

import Mathlib
import Definitions.hex_10.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernCurvatureLowerTriangularPositiveDiagonal
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_aa.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernCurvatureLowerTriangularPositiveDiagonalStatement
import Theorems.hex_08.hex_a4.Thm_GlobalTheory_ChernCalc_curv_lowerTriangular
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n s : ℕ) (T : V n → Matrix (Fin s) (Fin s) ℂ) (d : Fin s → V n → ℝ) (v : V n), MContDiffAt ∞ T v → (∀ i, 0 < d i v) → (∀ᶠ x in 𝓝 v, (∀ i j, i < j → T x i j = 0) ∧ ∀ i, T x i i = d i x) → ∀ ξ η, (∀ i j, j < i → curv T v ξ η i j = 0) ∧ ∀ i, curv T v ξ η i i = -leviForm (fun x => Real.log (d i x)) v ξ η := by
  first | exact @GlobalTheory.ChernCalc.curv_lowerTriangular | exact GlobalTheory.ChernCalc.curv_lowerTriangular | (intros; apply GlobalTheory.ChernCalc.curv_lowerTriangular <;> assumption)
end _root_.GlobalTheory.T
