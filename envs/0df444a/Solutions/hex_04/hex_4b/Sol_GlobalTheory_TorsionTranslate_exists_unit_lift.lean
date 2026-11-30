-- Prove2me | solution 1 for GlobalTheory.TorsionTranslate.exists_unit_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:20:35.504112+00:00
-- url     : https://prove2.me/submissions/b9b6e003-36f1-4b53-975f-f0667d6b740b

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_ae.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariant
import Definitions.hex_e3.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTranslateTorsion
import Theorems.hex_08.hex_be.Thm_GlobalTheory_TorsionTranslate_exists_lift
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_76.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory
open GlobalTheory.TorsionTranslate
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.TorsionTranslate
theorem _root_.solution {R : Type} [CommRing R] [IsLocalRing R] (I : Ideal R) [IsAdicComplete I R] (hI : I ≠ ⊤)
    (ρ : ∀ e : ℕ, Γ(Spec (CommRingCat.of (R ⧸ I ^ (e + 1))), ⊤)ˣ)
    (h : ∀ e z, gm (thickTrans R I e) z ⊤ (ρ (e + 1)) = gm (𝟙 _) z ⊤ (ρ e)) :
    ∃ u : Γ(Spec (CommRingCat.of R), ⊤)ˣ, ∀ (e : ℕ) (Z : Scheme.{0}) (r : Z ⟶ Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))
      (z : Z), gm (r ≫ thick R I e) z ⊤ u = gm r z ⊤ (ρ e) := by
  have nat : ∀ {A B : CommRingCat.{0}} (f : A ⟶ B) (c : Γ(Spec A, ⊤)),
      (Scheme.ΓSpecIso B).hom.hom ((Spec.map f).appTop.hom c) = f.hom ((Scheme.ΓSpecIso A).hom.hom c) :=
    fun f c => congrArg (fun q => q.hom c) (Scheme.ΓSpecIso_naturality f)
  obtain ⟨u, hu⟩ := exists_lift I (fun e => (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I ^ (e + 1)))).hom.hom (ρ e).val)
    (fun e => by
      refine (nat (CommRingCat.ofHom (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (e + 1)))))
        (ρ (e + 1)).val).symm.trans (congrArg _ ?_)
      apply TopCat.Presheaf.section_ext (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))).sheaf ⊤
      intro z hz
      have := congrArg Units.val (h e z)
      rw [gm_val _ z ⊤ trivial, gm_val _ z ⊤ trivial] at this
      exact this)
  have hunit : IsUnit u := by
    by_contra hn
    have h0 : IsUnit (Ideal.Quotient.mk (I ^ (0 + 1)) u) := (hu 0).symm ▸ (ρ 0).isUnit.map _
    obtain ⟨v, hv⟩ := h0.exists_right_inv
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (I ^ (0 + 1))), Ideal.Quotient.eq, zero_add, pow_one] at hv
    have m₁ : u * v ∈ IsLocalRing.maximalIdeal R := Ideal.mul_mem_right _ _ hn
    have m₂ := (IsLocalRing.maximalIdeal R).sub_mem m₁ (IsLocalRing.le_maximalIdeal hI hv)
    rw [sub_sub_cancel] at m₂
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 m₂)
  refine ⟨(hunit.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).unit, fun e Z r z => ?_⟩
  refine (gm_pull r (thick R I e) z ⊤ trivial _).symm.trans (congrArg (gm r z ⊤) (Units.ext ?_))
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I ^ (e + 1)))).hom).1
  refine (nat (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (e + 1)))) _).trans (Eq.trans ?_ (hu e))
  exact congrArg (Ideal.Quotient.mk (I ^ (e + 1)))
    (congrArg (fun q => q.hom u) (Scheme.ΓSpecIso (CommRingCat.of R)).inv_hom_id)
end GlobalTheory.TorsionTranslate
