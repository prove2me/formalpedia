-- Prove2me | solution 1 for GlobalTheory.EquivDesc.exists_invGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:46:58.461271+00:00
-- url     : https://prove2.me/submissions/a8fa882b-7c35-4fe9-b667-4afa0e803e38

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_47.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsStalkHom
import Theorems.hex_00.hex_42.Thm_GlobalTheory_EquivDesc_exists_stalk_hom
import Theorems.hex_45.hex_db.Thm_GlobalTheory_EquivDesc_mem_chart
import Theorems.hex_a2.hex_b5.Thm_GlobalTheory_EquivDesc_av_change
import Theorems.hex_86.hex_88.Thm_GlobalTheory_EquivDesc_av_mul
import Theorems.hex_86.hex_0c.Thm_GlobalTheory_EquivDesc_act_comp
import Theorems.hex_8e.hex_0f.Thm_GlobalTheory_EquivDesc_exists_diff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_59.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_ext_unit
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU TopologicalSpace
noncomputable section
open GlobalTheory GlobalTheory.EquivDesc
variable {S : Scheme.{0}}
variable {G B H : Over S} [GrpObj G] [GrpObj B] [GrpObj H] {q : G ⟶ B} {i : H ⟶ G} [IsMonHom q] [IsMonHom i]
  {L : LB G.left} {a : LB.Gen (LB.LinComb L (actφ i) ![1, -1])}
namespace GlobalTheory.EquivDesc
theorem _root_.solution [Flat q.left] [Surjective q.left] [QuasiCompact q.left] (hk : IsPullback i (toUnit _) q η[B])
    (hL : L.IsLB) (ha : a.IsGen) (hc : IsAct a) (V₀ : B.left.Opens) (τ : opn (q.left ⁻¹ᵁ V₀) ⟶ H)
    (hτ : ∀ (Z : Over S) (t : Z ⟶ H) (g g' : Z ⟶ opn (q.left ⁻¹ᵁ V₀)),
      g' ≫ opnι _ = (t ≫ i) * (g ≫ opnι _) → g' ≫ τ = t * (g ≫ τ)) (b : B.left) (hb : b ∈ V₀) :
    ∃ V : B.left.Opens, b ∈ V ∧ ∃ e, InvGen q a V e := by
  let U : G.left.Opens := q.left ⁻¹ᵁ V₀
  let j : opn U ⟶ G := opnι U
  let ρ : opn U ⟶ G := (τ⁻¹ ≫ i) * j
  have hρ₁ : ∀ {Z : Over S} (g : Z ⟶ opn U), ((g ≫ τ) ≫ i) * (g ≫ ρ) = g ≫ j := fun g => by
    rw [MonObj.comp_mul, ← Category.assoc, GrpObj.comp_inv, GrpObj.inv_comp, mul_inv_cancel_left]
  have hρ₂ : ∀ {Z : Over S} (t : Z ⟶ H) (g g' : Z ⟶ opn U), g' ≫ j = (t ≫ i) * (g ≫ j) → g' ≫ ρ = g ≫ ρ := by
    intro Z t g g' h
    apply mul_left_cancel (a := (g' ≫ τ) ≫ i)
    rw [hρ₁, hτ Z t g g' h, MonObj.mul_comp, _root_.mul_assoc, hρ₁, h]

  have : Surjective (q.left ∣_ V₀) := IsZariskiLocalAtTarget.restrict (P := @Surjective) ‹_› V₀
  let ρ' : U.toScheme ⟶ G.left := ρ.left
  have hd : ∀ {Z : Scheme.{0}} (g₁ g₂ : Z ⟶ U.toScheme), g₁ ≫ (q.left ∣_ V₀) = g₂ ≫ (q.left ∣_ V₀) →
      g₁ ≫ ρ' = g₂ ≫ ρ' := by
    intro Z g₁ g₂ e
    have e₀ : g₁ ≫ U.ι ≫ q.left = g₂ ≫ U.ι ≫ q.left := by
      rw [← morphismRestrict_ι, reassoc_of% e]
    let Z' : Over S := Over.mk (g₂ ≫ U.ι ≫ G.hom)
    let k₂ : Z' ⟶ opn U := Over.homMk g₂ rfl
    let k₁ : Z' ⟶ opn U := Over.homMk g₁ (by
      change g₁ ≫ U.ι ≫ G.hom = g₂ ≫ U.ι ≫ G.hom
      rw [← Over.w q, reassoc_of% e₀])
    obtain ⟨t, ht⟩ := exists_diff hk (k₂ ≫ j) (k₁ ≫ j) (Over.OverMorphism.ext e₀)
    exact congrArg (fun m => m.left) (hρ₂ t k₂ k₁ ht)
  obtain ⟨σ, hσ⟩ : ∃ σ : V₀.toScheme ⟶ G.left, (q.left ∣_ V₀) ≫ σ = ρ' := ⟨_, EffectiveEpi.fac _ ρ' hd⟩
  obtain ⟨k₀, hk₀⟩ := exists_chart hL (σ ⟨b, hb⟩)
  let V : B.left.Opens := V₀.ι ''ᵁ (σ ⁻¹ᵁ L.U k₀)
  have hV₀ : V ≤ V₀ := V₀.ι_image_le _
  have hV : ∀ {Z : Over S} (g : Z ⟶ opn U) (z : Z.left), q.left ((g ≫ j).left z) ∈ V → (g ≫ ρ).left z ∈ L.U k₀ := by
    rintro Z g z ⟨v, hv, e⟩
    have : v = (q.left ∣_ V₀) (g.left z) := Subtype.ext (e.trans
      (congrArg (fun m => m (g.left z)) (morphismRestrict_ι q.left V₀)).symm)
    subst this
    exact (congrArg (fun m : U.toScheme ⟶ G.left => m (g.left z) ∈ L.U k₀) hσ).mp hv
  let m : U.toScheme ⟶ (H ⊗ G).left := (lift τ ρ).left
  choose c hc₀ using fun k : L.ι => exists_ext_unit U.ι (m ⁻¹ᵁ LB.wchart L (actφ i) ![k, k₀])
    (pullU m _ (a.s ![k, k₀]))
  have mem : ∀ {Z : Over S} (g : Z ⟶ opn U) (z : Z.left) (k), q.left ((g ≫ j).left z) ∈ V → (g ≫ j).left z ∈ L.U k →
      m (g.left z) ∈ LB.wchart L (actφ i) ![k, k₀] := fun g z k h₁ h₂ => by
    have := mem_chart (i := i) (g ≫ τ) (g ≫ ρ) z (by rw [hρ₁]; exact h₂) (hV g z h₁)
    rw [← comp_lift] at this
    exact this
  have le : ∀ k, q.left ⁻¹ᵁ V ⊓ L.U k ≤ U.ι ''ᵁ (m ⁻¹ᵁ LB.wchart L (actφ i) ![k, k₀]) := fun k y hy =>
    ⟨⟨y, hV₀ hy.1⟩, mem (𝟙 _) ⟨y, hV₀ hy.1⟩ k hy.1 hy.2, rfl⟩
  have ev : ∀ {Z : Over S} (g : Z ⟶ opn U) (z : Z.left) (k), q.left ((g ≫ j).left z) ∈ V → (g ≫ j).left z ∈ L.U k →
      gm (g ≫ j).left z _ (res (le k) (c k)) = av a (g ≫ τ) (g ≫ ρ) z k k₀ := fun g z k h₁ h₂ => by
    rw [av, ← comp_lift]
    exact (gm_res _ z (le k) ⟨h₁, h₂⟩ _).trans ((hc₀ k _ g.left z (mem g z k h₁ h₂)).trans
      (gm_pull g.left m z _ (mem g z k h₁ h₂) _))

  have loc : ∀ {T : Over S} (x : T ⟶ G) (z : T.left), q.left (x.left z) ∈ V → ∃ (T' : Over S) (κ : T' ⟶ T)
      (_ : IsOpenImmersion κ.left) (z' : T'.left) (g : T' ⟶ opn U), κ.left z' = z ∧ g ≫ j = κ ≫ x := fun x z h =>
    ⟨opn (x.left ⁻¹ᵁ U), opnι _, inferInstanceAs (IsOpenImmersion (x.left ⁻¹ᵁ U).ι), ⟨z, hV₀ h⟩,
      Over.homMk (x.left ∣_ U) (by
        change (x.left ∣_ U) ≫ U.ι ≫ G.hom = (x.left ⁻¹ᵁ U).ι ≫ _
        rw [morphismRestrict_ι_assoc, Over.w]), rfl, Over.OverMorphism.ext (morphismRestrict_ι _ _)⟩
  refine ⟨V, ⟨⟨b, hb⟩, hk₀, rfl⟩, fun k => res (le k) (c k), fun Y f y k k' h₀ h₁ h₂ => ?_,
    fun T t x z k₁ k₂ h₀ h₁ h₂ => ?_⟩
  · let x : Over.mk (f ≫ G.hom) ⟶ G := Over.homMk f rfl
    obtain ⟨T', κ, _, z, g, rfl, hg⟩ := loc x y h₀
    obtain ⟨Φ, hΦ, HΦ⟩ := exists_stalk_hom κ.left z
    have e : κ.left ≫ f = (g ≫ j).left := congrArg (fun m => m.left) hg.symm
    have p : f (κ.left z) = (g ≫ j).left z := congrArg (fun m => m z) e
    apply hΦ
    rw [map_mul, HΦ _ f (q.left ⁻¹ᵁ V ⊓ L.U k) _ ⟨h₀, h₁⟩, HΦ _ f (q.left ⁻¹ᵁ V ⊓ L.U k') _ ⟨h₀, h₂⟩,
      HΦ _ f (L.U k ⊓ L.U k') _ ⟨h₁, h₂⟩, e]
    rw [p] at h₀ h₁ h₂
    rw [ev g z k h₀ h₁, ev g z k' h₀ h₂, av_change ha _ _ z (by rw [hρ₁]; exact h₁) (hV g z h₀)
      (by rw [hρ₁]; exact h₂) (hV g z h₀), hρ₁, gm_self hL _ z (hV g z h₀), inv_one, _root_.mul_one]
  · obtain ⟨T', κ, _, z, g, rfl, hg⟩ := loc x z h₀
    obtain ⟨Φ, hΦ, HΦ⟩ := exists_stalk_hom κ.left z
    have hq := act_comp hk (κ ≫ t) (g ≫ j)
    obtain ⟨g', hg'⟩ : ∃ g' : T' ⟶ opn U, g' ≫ j = ((κ ≫ t) ≫ i) * (g ≫ j) :=
      ⟨Over.homMk (IsOpenImmersion.lift U.ι (((κ ≫ t) ≫ i) * (g ≫ j)).left (by
        rintro _ ⟨y, rfl⟩
        rw [Scheme.Opens.range_ι]
        exact (congrArg (fun m => m y ∈ V₀) hq).mpr (g.left y).2)) ((IsOpenImmersion.lift_fac_assoc U.ι _ _ G.hom).trans
          (Over.w _)), Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩
    have e : κ.left ≫ x.left = (g ≫ j).left := congrArg (fun m => m.left) hg.symm
    have e' : κ.left ≫ ((t ≫ i) * x).left = (g' ≫ j).left := by
      rw [hg', hg, ← Over.comp_left, MonObj.comp_mul, Category.assoc]
    have e'' : κ.left ≫ (lift t x).left = (lift (κ ≫ t) (g ≫ j)).left := by
      rw [hg, ← Over.comp_left, comp_lift]
    have p : x.left (κ.left z) = (g ≫ j).left z := congrArg (fun m => m z) e
    have p' : ((t ≫ i) * x).left (κ.left z) = (g' ≫ j).left z := congrArg (fun m => m z) e'
    have h₀' : q.left (((t ≫ i) * x).left (κ.left z)) ∈ V :=
      (congrArg (fun m => m (κ.left z) ∈ V) (act_comp hk t x)).mpr h₀
    have A : Φ (av a t x (κ.left z) k₁ k₂) = av a (κ ≫ t) (g ≫ j) z k₁ k₂ :=
      (HΦ _ _ _ _ (mem_chart t x _ h₁ h₂)).trans
        (congrArg (fun r => gm r z (LB.wchart L (actφ i) ![k₁, k₂]) (a.s ![k₁, k₂])) e'')
    apply hΦ
    rw [map_mul, A, HΦ _ ((t ≫ i) * x).left (q.left ⁻¹ᵁ V ⊓ L.U k₁) _ ⟨h₀', h₁⟩,
      HΦ _ x.left (q.left ⁻¹ᵁ V ⊓ L.U k₂) _ ⟨h₀, h₂⟩, e, e']
    rw [p] at h₀ h₂
    rw [p'] at h₀' h₁
    rw [ev g z k₂ h₀ h₂, ev g' z k₁ h₀' h₁, hτ _ _ _ _ hg', hρ₂ _ _ _ hg', av_mul hL ha hc _ _ _ z (k₂ := k₂)
      (by rw [MonObj.mul_comp, _root_.mul_assoc, hρ₁, ← hg']; exact h₁) (by rw [hρ₁]; exact h₂) (hV g z h₀), hρ₁]
end GlobalTheory.EquivDesc
