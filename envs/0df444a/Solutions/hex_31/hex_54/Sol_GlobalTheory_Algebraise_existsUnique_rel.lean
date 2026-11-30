-- Prove2me | solution 1 for GlobalTheory.Algebraise.existsUnique_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T10:04:57.20505+00:00
-- url     : https://prove2.me/submissions/e18fc0f5-6e17-43ad-992f-d511b0477920

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_de.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecOfCompatible
import Definitions.hex_b5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquivStatement
import Definitions.hex_1c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRing
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HomExtOfSecPullEq
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_2c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfCompatibleAbelianThickenings
import Theorems.hex_84.hex_bb.Thm_GlobalTheory_Algebraise_exists_down
import Theorems.hex_24.hex_3f.Thm_GlobalTheory_Algebraise_thickMap_fstG
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_86.hex_fe.Thm_GlobalTheory_SectionLimit_existsUnique_sec_of_compatible
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_3f.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_down
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Algebraise
open ReciprocityTheory.ChartRestriction.G.Geo.Tor SectionRingIso TopologicalSpace
variable {R : Type} [CommRing R] [IsLocalRing R] (I : Ideal R) [IsAdicComplete I R]
variable [IsNoetherianRing R]
namespace GlobalTheory.Algebraise
theorem _root_.solution (hS : SecBaseChangeSt) (P : PolAV (Spec (CommRingCat.of R))) {X : Scheme.{0}} {L : LB X}
    (hL : L.IsLB) (g : ∀ e, (thickObj R I e P.A).left ⟶ X)
    (v : ∀ e, LB.Iso (P.L.pull (fstG I e P.A).left) (L.pull (g e))) (hv : ∀ e, (v e).IsGen)
    (hg : ∀ e, thickMap R I e P.A ≫ g (e + 1) = g e)
    (hc : ∀ (e : ℕ) (Z : Scheme.{0}) (r : Z ⟶ (thickObj R I e P.A).left) (z : Z) (j : L.ι) (j' : P.L.ι),
      g e (r z) ∈ L.U j → (fstG I e P.A).left (r z) ∈ P.L.U j' →
      gw (v (e + 1)) (r ≫ thickMap R I e P.A) z j (fun _ => j') = gw (v e) r z j (fun _ => j'))
    {n : ℕ} (hn : 1 ≤ n) (b : H0 L n) :
    ∃! a : H0 P.L n, Rel (T := fun e => (thickObj R I e P.A).left) g (fun e => (fstG I e P.A).left) v a b := by
  choose s hs using fun e => exists_down hL P.isLB (g e) (fstG I e P.A).left (v e) (hv e) b
  have cancel : ∀ {T : Type} [CommRing T] (u : Tˣ) {x y : T}, u.val ^ n * x = u.val ^ n * y → x = y :=
    fun u _ _ h => (u.isUnit.pow n).mul_left_cancel h
  have sv : ∀ (a : H0 P.L n) (Z : Scheme.{0}) (q : Z ⟶ P.A.left) (z : Z) (J),
      sval a q z J = vl a q z (fun _ => J q) := fun a Z q z J =>
    sval_of a q z J (fun _ => J q) fun _ => by rw [Category.comp_id]
  obtain ⟨a, ha, hu⟩ := SectionLimit.existsUnique_sec_of_compatible hS R I P n hn s fun e Z r z J hJ => by
    obtain ⟨j, hj⟩ := exists_chart hL (g e (r z))
    have hj' : (fstG I e P.A).left (r z) ∈ P.L.U (J (r ≫ (fstG I e P.A).left)) := hJ _
    have e₁ : (r ≫ thickMap R I e P.A) ≫ g (e + 1) = r ≫ g e := by rw [Category.assoc, hg]
    have e₂ : (r ≫ thickMap R I e P.A) ≫ (fstG I (e + 1) P.A).left = r ≫ (fstG I e P.A).left := by
      rw [Category.assoc, thickMap_fstG]
    have h₁ := hs (e + 1) Z (r ≫ thickMap R I e P.A) z j (J (r ≫ (fstG I e P.A).left))
      ((congrArg (fun q : Z ⟶ X => q z ∈ L.U j) e₁).mpr hj)
      ((congrArg (fun q : Z ⟶ P.A.left => q z ∈ P.L.U _) e₂).mpr hj')
    rw [e₁, hc e Z r z j _ hj hj', hs e Z r z j _ hj hj'] at h₁
    exact (sval_of (s (e + 1)) _ z J (fun _ => J (r ≫ (fstG I e P.A).left)) fun _ => congrArg J e₂).trans
      (cancel _ h₁).symm
  refine ⟨a, fun e Z r z j j' hj hj' => ?_, fun a' ha' => hu a' fun e Z r z J hJ => ?_⟩
  · obtain ⟨J, hJ, eJ⟩ := exists_good P.L P.isLB z (K := Fin 1) (fun _ => r ≫ (fstG I e P.A).left) (fun _ => j')
      (fun _ _ _ => rfl) (fun _ => hj')
    have := ha e Z r z J hJ
    rw [sv, eJ 0, sval_of (s e) r z J (fun _ => j') fun _ => eJ 0] at this
    rw [this]
    exact hs e Z r z j j' hj hj'
  · obtain ⟨j, hj⟩ := exists_chart hL (g e (r z))
    have hj' : (fstG I e P.A).left (r z) ∈ P.L.U (J (r ≫ (fstG I e P.A).left)) := hJ _
    rw [sv]
    exact cancel _ ((ha' e Z r z j _ hj hj').symm.trans (hs e Z r z j _ hj hj'))
end GlobalTheory.Algebraise
