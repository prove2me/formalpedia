-- Prove2me | solution 1 for GlobalTheory.CMCurveTest.mul_eq_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:31:26.713408+00:00
-- url     : https://prove2.me/submissions/f83e757a-dccb-4b57-89a6-6e7fb0dcbc81

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_15.hex_ba.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_PrimeSpectrumDualEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped UpperHalfPlane
open GlobalTheory GlobalTheory.CMCurveTest
namespace GlobalTheory.CMCurveTest
theorem _root_.solution {S : Scheme.{0}} (P : Out.PolAV S) (a b : P.A ⟶ P.A) : a * b = lift a b ≫ μ[P.A] := rfl
end GlobalTheory.CMCurveTest
