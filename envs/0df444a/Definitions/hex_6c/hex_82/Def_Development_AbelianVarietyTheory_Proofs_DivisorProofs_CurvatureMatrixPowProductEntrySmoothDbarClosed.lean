-- Prove2me | Definitions.hex_6c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureMatrixPowProductEntrySmoothDbarClosed
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureMatrixPowProductEntrySmoothDbarClosed
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:02:40.629903+00:00
-- url     : https://prove2.me/theorems/6c82dd04-fea3-5b06-93ea-528bfbecca79
-- title:
--   Curvature Matrix Pow Product Entry Smooth Dbar Closed
-- statement:
--   Definitions and structural lemmas for Curvature Matrix Pow Product Entry Smooth Dbar Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvatureMatrixPowProductEntrySmoothDbarClosed.lean

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_d6.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarOperatorLocalCalculusComplexFormsStatement
import Definitions.hex_8b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCoefficientFormsClosedUnderOperationsStatement
import Definitions.hex_45.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureMatrixEvenFormsEntriesSmoothCoefficientStatement
import Definitions.hex_dc.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarCurvatureMatrixEvenFormsEqZeroStatement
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
namespace GlobalTheory.PowCurv
def Good (n : ℕ) (v : V n) (f : V n → Ev n) : Prop :=
  (∀ S, ContDiffAt ℝ ∞ (fun x => (bas n).repr ((f x : Alt n)) S) v) ∧ dbarAt (fun x => (f x : Alt n)) v = 0
variable {n : ℕ} {v : V n}
variable {r : Type} [Fintype r] [DecidableEq r]
end GlobalTheory.PowCurv


