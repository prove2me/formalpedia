-- Prove2me | solution 1 for UpperTheory.V.Loc.OrdinaryDeformation.glue_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:19:05.159655+00:00
-- url     : https://prove2.me/submissions/43ab2847-9130-44e3-aea2-2e2ecf139335

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_d3.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmSub
import Definitions.hex_c1.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmProd
import Definitions.hex_60.hex_04.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjugationByInvolution
import Definitions.hex_a5.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AntidiagonalConjugation
import Definitions.hex_b9.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SignActionTheta
import Definitions.hex_ae.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OrdinaryDeformation
import Theorems.hex_ee.hex_13.Thm_UpperTheory_V_Loc_OrdinaryDeformation_gg_ext
import Theorems.hex_ff.hex_87.Thm_UpperTheory_V_Loc_OrdinaryDeformation_glue_GL
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Topology
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.OrdinaryDeformation
variable {G R S T U : Type} [Group G] [CommRing R] [CommRing S] [CommRing T] [CommRing U] {m : ℕ}
namespace UpperTheory.V.Loc.OrdinaryDeformation
theorem _root_.solution (f₁ : R →+* S) (f₂ : R →+* T) (q₁ : S →+* U) (q₂ : T →+* U)
    (hf : ∀ x y, f₁ x = f₁ y → f₂ x = f₂ y → x = y)
    (hq : ∀ s t, q₁ s = q₂ t → ∃ x, f₁ x = s ∧ f₂ x = t) (r₁ : G →* GG m S) (r₂ : G →* GG m T)
    (h : (GG.map q₁).comp r₁ = (GG.map q₂).comp r₂) :
    ∃ r : G →* GG m R, (GG.map f₁).comp r = r₁ ∧ (GG.map f₂).comp r = r₂ := by
  have hg : ∀ g, GG.map q₁ (r₁ g) = GG.map q₂ (r₂ g) := fun g => DFunLike.congr_fun h g
  choose n h1 h2 using fun g => glue_GL f₁ f₂ q₁ q₂ hf hq (r₁ g).left (r₂ g).left
    (congrArg SemidirectProduct.left (hg g))
  let x : G → GG m R := fun g => ⟨n g, (r₁ g).right⟩
  have e1 : ∀ g, GG.map f₁ (x g) = r₁ g := fun g => SemidirectProduct.ext (h1 g) rfl
  have e2 : ∀ g, GG.map f₂ (x g) = r₂ g := fun g =>
    SemidirectProduct.ext (h2 g) (congrArg SemidirectProduct.right (hg g) :)
  refine ⟨MonoidHom.mk' x fun g g' => gg_ext f₁ f₂ hf ?_ ?_, MonoidHom.ext e1, MonoidHom.ext e2⟩
  · rw [map_mul, e1, e1, e1, map_mul]
  · rw [map_mul, e2, e2, e2, map_mul]
end UpperTheory.V.Loc.OrdinaryDeformation
