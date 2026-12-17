-- Prove2me | solution 1 for GlobalTheory.ChernCalc.HoloPull.curvEv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:51:34.523223+00:00
-- url     : https://prove2.me/submissions/f9957b39-41e7-4efa-bb11-b4a0c5a77b1d

import Mathlib
import Definitions.hex_ba.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullAevalSym
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_c7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvPolyPullback
import Definitions.hex_7c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePowerPullbackHolomorphic
import Theorems.hex_06.hex_c0.Thm_GlobalTheory_PrincipalIntegral_sym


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
set_option autoImplicit false
open GlobalTheory GlobalTheory.ChernCalc GlobalTheory.ChernCalc.HoloPull
variable {n n' : ℕ} {r : Type} [Fintype r] [DecidableEq r] {G : V n → Matrix r r ℂ} {φ : V n' → V n} {w : V n'}
namespace GlobalTheory.ChernCalc.HoloPull
theorem _root_.solution (G : V n → Matrix r r ℂ) (v : V n) :
    curvEv G v = (aeval sym : MvPolynomial (Fin n × Fin n) ℂ →ₐ[ℂ] Ev n).mapMatrix (curvPoly G v) := rfl
end GlobalTheory.ChernCalc.HoloPull
