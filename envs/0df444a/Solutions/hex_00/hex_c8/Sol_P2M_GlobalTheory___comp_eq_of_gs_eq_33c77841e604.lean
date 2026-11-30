-- Prove2me | solution 1 for P2M_GlobalTheory___comp_eq_of_gs_eq_33c77841e604
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:10:59.410751+00:00
-- url     : https://prove2.me/submissions/426354f3-de36-49fe-9b94-5bb656b6a11d

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HomExtOfSecPullEq
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor LBGerm
namespace GlobalTheory
theorem _root_.solution {X Z : Scheme.{0}} (f g : Z ⟶ X) {U : X.Opens} (hU : IsAffineOpen U) (W : Z.Opens)
    (hf : W ≤ f ⁻¹ᵁ U) (hg : W ≤ g ⁻¹ᵁ U) (h : ∀ (a : Γ(X, U)), ∀ z ∈ W, gs f z U a = gs g z U a) :
    W.ι ≫ f = W.ι ≫ g := by
  have key : ∀ (U' : X.Opens) (hU' : U' = U) (V : Z.Opens) (hV : V ≤ W) (e₁ : V ≤ f ⁻¹ᵁ U') (e₂ : V ≤ g ⁻¹ᵁ U'),
      f.appLE U' V e₁ = g.appLE U' V e₂ := by
    intro U' hU' V hV e₁ e₂
    subst hU'
    ext a
    refine TopCat.Presheaf.section_ext Z.sheaf V _ _ fun z hz => ?_
    have hfz : f z ∈ U' := e₁ hz
    have hgz : g z ∈ U' := e₂ hz
    have := h a z (hV hz)
    rw [gs_eq f z U' hfz, gs_eq g z U' hgz] at this
    simp only [Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply]
    erw [Z.presheaf.germ_res_apply, Z.presheaf.germ_res_apply]
    exact this
  rw [← f.resLE_comp_ι hf, ← g.resLE_comp_ι hg]
  congr 1
  have : IsAffine U := hU
  apply ext_of_isAffine
  show (Scheme.Hom.resLE f U W hf).app ⊤ = (Scheme.Hom.resLE g U W hg).app ⊤
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE, Scheme.Hom.resLE_appLE, Scheme.Hom.resLE_appLE]
  exact key _ (Scheme.Opens.ι_image_top U) _ (Scheme.Opens.ι_image_le _ _) _ _
end GlobalTheory
