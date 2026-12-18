-- Prove2me | solution 1 for GlobalTheory.AV.AbVar.linTrace_eq_neg_nextCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T21:54:15.430965+00:00
-- url     : https://prove2.me/submissions/b476b46f-6a3a-431e-aadc-a1338f64c070

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_8e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyDegreePolynomialMapEqCharpolyRatioStatement
import Definitions.hex_f2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyEndCharpolySpecStatement
import Definitions.hex_de.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleFreeFinrankTwoMulDim
import Definitions.hex_4d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndCharpolyTateDetDegreeTrace
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar
namespace GlobalTheory.AV.AbVar
theorem _root_.solution {F W : Type} [Field F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (g : Module.End F W) :
    LinearMap.trace F W g = -g.charpoly.nextCoeff := by
  classical
  let b := Module.finBasis F W
  rw [LinearMap.trace_eq_matrix_trace F b, Matrix.trace_eq_neg_charpoly_nextCoeff,
    LinearMap.charpoly_toMatrix]
end GlobalTheory.AV.AbVar
