-- Prove2me | solution 1 for GlobalTheory.Obs.Model.shPre_isFun_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:44:03.475376+00:00
-- url     : https://prove2.me/submissions/fdbed779-0435-4cba-851d-bc93cc8093b1

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsOb1NeZero
import Theorems.hex_51.hex_51.Thm_GlobalTheory_Obs_Model_sh_comp
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open CategoryTheory AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Obs GlobalTheory.Obs.Model
open Polynomial
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {π : R →+* R₀} {R₁ : Type} [CommRing R₁] [Algebra R₀ R₁]
variable (hI : I ^ 2 = 0) (hs : Function.Surjective π) (hk : RingHom.ker π = I)
variable {C : Type} [Category.{0} C]
namespace GlobalTheory.Obs.Model
theorem _root_.solution (c : ∀ T T' : C, (T ⟶ T') → I) : (shPre hs hk c).IsFun ↔
    ∀ ⦃T T' T'' : C⦄ (a : T ⟶ T') (b : T' ⟶ T''), c _ _ (a ≫ b) = c _ _ a + c _ _ b := by
  refine ⟨fun h T T' T'' a b ↦ ?_, fun h T T' T'' a b x ↦ ?_⟩
  · have e : sh (c _ _ (a ≫ b)) X = ((sh (c _ _ b)).comp (sh (c _ _ a))) X := h a b X
    rw [sh_comp, aeval_X, aeval_X, add_right_inj, C_inj] at e
    exact Subtype.ext e
  · change sh (c _ _ (a ≫ b)) x = ((sh (c _ _ b)).comp (sh (c _ _ a))) x
    rw [sh_comp, h]
end GlobalTheory.Obs.Model
