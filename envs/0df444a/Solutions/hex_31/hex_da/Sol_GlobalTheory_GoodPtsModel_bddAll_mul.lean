-- Prove2me | solution 1 for GlobalTheory.GoodPtsModel.bddAll_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:09:27.441233+00:00
-- url     : https://prove2.me/submissions/b3ea5a75-b709-4c9a-b10e-6369ba17f672

import Mathlib
import Definitions.hex_37.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGood
import Definitions.hex_56.hex_86.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGoodOfBddAll
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b5.hex_5f.Thm_Formalism_L2_Pj_evalAt_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GoodPtsModel
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GoodPts
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
variable {la : HeightOneSpectrum (𝓞 c.F)}
private theorem evI_mul_non_galois_descent {T : CDVR} {io : c.F →+* T.Fr} (y : IntFr Xo c T io) (f g : Rul Xo c) :
    evI y (f * g) = evI y f * evI y g := by
  letI := io.toAlgebra
  exact evalAt_mul _ _ f g _
end GlobalTheory.GoodPtsModel
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodPtsModel
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GoodPts
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
variable {la : HeightOneSpectrum (𝓞 c.F)}
namespace GlobalTheory.GoodPtsModel
theorem _root_.solution {κ μ : c.F} {f g : Rul Xo c} (hf : BddAll Xo c la κ f) (hg : BddAll Xo c la μ g) :
    BddAll Xo c la (κ * μ) (f * g) := by
  intro T io e ho y hy
  rw [evI_mul_non_galois_descent, map_mul, mul_mul_mul_comm]
  exact (algebraMap T.V T.Fr).range.mul_mem (hf T io e ho y hy) (hg T io e ho y hy)
end GlobalTheory.GoodPtsModel
