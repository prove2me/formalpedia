-- Prove2me | solution 1 for GlobalTheory.TransUnit.ThetaLaw.negH_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:07:13.545784+00:00
-- url     : https://prove2.me/submissions/b1776824-937d-41ed-9acf-7914c5af96d3

import Mathlib
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
import Definitions.hex_28.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentials
import Definitions.hex_0e.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EvalThetaSeriesMulQuadraticPartials

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.TransUnit
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing GlobalTheory.PlaceInt.ThetaInt
open GlobalTheory GlobalTheory.TransUnit GlobalTheory.TransUnit.ThetaLaw
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB V d O) {n : ℕ}
variable (K : Type) [CommRing K] [Algebra ℚ K] [Algebra V K] {h : PS K 2 d}
namespace GlobalTheory.TransUnit.ThetaLaw
theorem _root_.solution (hh : B.IsCanonGauge K h) (a b : zeroPts B n) :
    ((negH B K hh a b).toAdd : PS K n d) = -ev ![mp K a.1.1, mp K b.1.1] h := rfl
end GlobalTheory.TransUnit.ThetaLaw
