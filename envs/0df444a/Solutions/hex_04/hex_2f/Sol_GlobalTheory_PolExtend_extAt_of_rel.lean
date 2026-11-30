-- Prove2me | solution 1 for GlobalTheory.PolExtend.extAt_of_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:30:07.345689+00:00
-- url     : https://prove2.me/submissions/8661a875-44a0-4b4c-88d6-9a5afb4ebd91

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Definitions.hex_2c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfCompatibleAbelianThickenings
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOpenNonzeroLocusOfUniversallyClosed
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
import Definitions.hex_dd.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldIntegralClosurePadicInt
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_c9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolAVIsoExtendsOfIsIntegrallyClosed
import Theorems.hex_36.hex_e9.Thm_GlobalTheory_PolExtend_exists_iso_dvr
import Theorems.hex_84.hex_bb.Thm_GlobalTheory_Algebraise_exists_down
import Theorems.hex_c0.hex_c9.Thm_GlobalTheory_Algebraise_mem_wc
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_9b.hex_cd.Thm_GlobalTheory_DvrModel_isOpenImmersion_generic
import Theorems.hex_87.hex_3a.Thm_GlobalTheory_GenericExtend_exists_lift
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_GenericExtend_exists_specializes_mem_range
import Theorems.hex_98.hex_6f.Thm_GlobalTheory_GenericExtend_extAt_of_generic
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_ef.hex_3e.Thm_GlobalTheory_PrimeSection_isDiscreteValuationRing_stalk
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_43.hex_91.Thm_GlobalTheory_genericPoint_mem_opens
import Theorems.hex_b8.hex_93.Thm_GlobalTheory_isIntegral_of_geometricallyIntegral
import Theorems.hex_79.hex_b7.Thm_GlobalTheory_isIso_stalkMap_of_flat_of_surjectiveOnStalks
import Theorems.hex_5a.hex_ab.Thm_GlobalTheory_isNormalScheme_of_smooth
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_3f.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_down
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.PolExtend
open GlobalTheory.Algebraise GlobalTheory.SectionRingIso GlobalTheory.GenericExtend TopologicalSpace
namespace GlobalTheory.PolExtend
theorem _root_.solution {S U P X : Scheme.{0}} [IsLocallyNoetherian S] [GlobalTheory.IsNormalScheme S] (j : U ⟶ S)
    [IsPreimmersion j] [Flat j] [IsDominant j] [QuasiCompact j] (p : P ⟶ S) [Smooth p] [GeometricallyIntegral p]
    {e : S ⟶ P} (he : e ≫ p = 𝟙 S) {L : LB X} {L' : LB P} (hL : L.IsLB) (hL' : L'.IsLB)
    {g : pullback p j ⟶ X} (v : LB.Iso (L'.pull (pullback.fst p j)) (L.pull g)) (hv : v.IsGen) {e₀ : S ⟶ X}
    {eU : U ⟶ pullback p j} (w : eU ≫ pullback.fst p j = j ≫ e) {j₀ : L.ι} {j₀' : L'.ι}
    (h₀ : ∀ s, e₀ s ∈ L.U j₀) (h₀' : ∀ s, e s ∈ L'.U j₀')
    (hn : ∀ (T : Scheme.{0}) (κ : T ⟶ U) (z : T), gw v (κ ≫ eU) z j₀ (fun _ => j₀') = 1)
    (hG : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (l : Sp V ⟶ S)
      (κ : Sp (FractionRing V) ⟶ U), κ ≫ j = jK V ≫ l → ∃ G : pullback p l ⟶ X,
        (∀ ψ : pullback (pullback.snd p l) (jK V) ⟶ pullback p j,
          ψ ≫ pullback.fst p j = pullback.fst _ _ ≫ pullback.fst p l → ψ ≫ g = pullback.fst _ _ ≫ G) ∧
        ∀ eV : Sp V ⟶ pullback p l, eV ≫ pullback.fst p l = l ≫ e → eV ≫ pullback.snd p l = 𝟙 _ →
          eV ≫ G = l ≫ e₀)
    {n : ℕ} (b : H0 L n) (a : L'.ι) (τ : Γ(pullback p j, pullback.fst p j ⁻¹ᵁ L'.U a))
    (hτ : ∀ (T : Scheme.{0}) (r : T ⟶ pullback p j) (z : T) (i : L.ι), g (r z) ∈ L.U i →
      pullback.fst p j (r z) ∈ L'.U a →
      vl b (r ≫ g) z (fun _ => i) = (gw v r z i (fun _ => a)).val ^ n * gs r z _ τ)
    (y : P) (hx : Order.coheight (p y) = 1) (ha : y ∈ L'.U a) : ExtAt (pullback.fst p j) (L'.U a) τ y := by
  have := isNormalScheme_of_smooth p
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have := isIso_stalkMap_of_flat_of_surjectiveOnStalks (pullback.fst p j)
  have := IsNormalScheme.of_isIso_stalkMap (pullback.fst p j)
  have := IsNormalScheme.isDiscreteValuationRing_stalk hx
  let V : Type := S.presheaf.stalk (p y)
  let K : Type := FractionRing V
  let l : Spec (.of V) ⟶ S := S.fromSpecStalk (p y)
  have : IsPreimmersion l := inferInstanceAs (IsPreimmersion (S.fromSpecStalk (p y)))
  have hl : Set.range l = {ξ | ξ ⤳ p y} := Scheme.range_fromSpecStalk
  let m : Spec (.of K) ⟶ Spec (.of V) := Spec.map (CommRingCat.ofHom (algebraMap V K))
  obtain ⟨κ, hκ⟩ := exists_lift j (m ≫ l) (by
    rintro _ ⟨o, rfl⟩
    obtain ⟨ξ, hξ, hξy⟩ := exists_specializes_mem_range j (p y)
    obtain ⟨v, rfl⟩ : ξ ∈ Set.range l := hl ▸ hξy
    have hv : m o ⤳ v := (PrimeSpectrum.le_iff_specializes (m o) v).1 (by
      intro c hc
      have hc' : algebraMap V K c ∈ o.asIdeal := hc
      rw [Ideal.eq_bot_of_prime o.asIdeal, Ideal.mem_bot,
        map_eq_zero_iff _ (IsFractionRing.injective V K)] at hc'
      rw [hc']
      exact Ideal.zero_mem _)
    exact (Flat.generalizingMap j).stableUnderGeneralization_range (hv.map l.continuous) hξ)
  let φ := pullback.fst p l
  let f := pullback.snd p l
  let k := pullback.fst f m
  let fK := pullback.snd f m
  have hK : IsPullback k fK f m := .of_hasPullback f m
  have := DvrModel.isIntegral_of_geometricallyIntegral hK
  have := DvrModel.isIntegral hK
  have := DvrModel.isOpenImmersion_generic hK
  let ψ : pullback f m ⟶ pullback p j := pullback.lift (k ≫ φ) (fK ≫ κ) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hK.w, Category.assoc, Category.assoc, hκ])
  have hψ : ψ ≫ pullback.fst p j = k ≫ φ := pullback.lift_fst _ _ _
  let eV : Spec (.of V) ⟶ pullback p l := pullback.lift (l ≫ e) (𝟙 _) (by simp [he])
  have heV : eV ≫ φ = l ≫ e := pullback.lift_fst _ _ _
  have heV' : eV ≫ f = 𝟙 _ := pullback.lift_snd _ _ _
  let eK : Spec (.of K) ⟶ pullback f m := pullback.lift (m ≫ eV) (𝟙 _) (by simp [heV'])
  have heK : eK ≫ k = m ≫ eV := pullback.lift_fst _ _ _
  have hek : eK ≫ ψ = κ ≫ eU := by
    rw [← cancel_mono (pullback.fst p j), Category.assoc, hψ, reassoc_of% heK, heV, Category.assoc, w,
      reassoc_of% hκ]
  obtain ⟨G, hG₁, hG₂⟩ := hG V l κ hκ
  have hψg : ψ ≫ g = k ≫ G := hG₁ ψ hψ
  obtain ⟨u, hu, huv⟩ := exists_iso_dvr hK hL hL' v hv hψg hψ heV' heK (j₀ := j₀) (j₀' := j₀')
    (fun t => by rw [← Scheme.Hom.comp_apply, hG₂ eV heV heV']; exact h₀ _)
    (fun t => by rw [← Scheme.Hom.comp_apply, heV]; exact h₀' _) (fun z => by rw [hek]; exact hn _ _ _)
  obtain ⟨s, hs⟩ := Algebraise.exists_down hL hL' G φ u hu b
  have hW : ∀ A : P.Opens, k ⁻¹ᵁ φ ⁻¹ᵁ A ≤ ψ ⁻¹ᵁ pullback.fst p j ⁻¹ᵁ A := fun A => by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hψ]
  have hle : φ ⁻¹ᵁ L'.U a ≤ LB.wchart L' (fun _ : Fin 1 => φ) (fun _ => a) := fun x hx => mem_wc.2 hx
  have hst : (k.appLE _ _ le_rfl).hom (resG _ hle (s.f fun _ => a)) = (ψ.appLE _ _ (hW (L'.U a))).hom τ := by
    refine fn_ext fun z hz => ?_
    obtain ⟨i, hi⟩ := exists_chart hL (G (k z))
    have hi' : g (ψ z) ∈ L.U i := by rwa [← Scheme.Hom.comp_apply, hψg]
    have h₁ := hs _ (𝟙 _ ≫ k) z i a hi hz
    have h₂ := hτ _ (𝟙 _ ≫ ψ) z i hi' (hW _ hz)
    rw [Category.assoc, hψg, ← Category.assoc, h₁, huv _ (𝟙 _) z i a hi hz] at h₂
    refine (gs_res (𝟙 _) z le_rfl hz _).trans ((gs_pull (𝟙 _) k z _ hz _).trans
      ((gs_res _ z hle hz _).trans ((((Units.isUnit _).pow n).mul_left_cancel h₂).trans ?_)))
    exact ((gs_res (𝟙 _) z (hW _) hz _).trans (gs_pull (𝟙 _) ψ z _ (hW _ hz) _)).symm
  obtain ⟨h, hh⟩ : y ∈ Set.range φ := by
    rw [Scheme.Pullback.range_fst, Set.mem_preimage, hl]
    exact specializes_rfl
  obtain ⟨z, hz⟩ : genericPoint (pullback p l :) ∈ k.opensRange :=
    have : Nonempty k.opensRange := ⟨⟨k (Nonempty.some inferInstance), _, rfl⟩⟩
    genericPoint_mem_opens _
  have hg : ∀ y, y ⤳ φ h → φ (k z) ⤳ y := fun y hy => by
    obtain ⟨h', rfl⟩ : y ∈ Set.range φ := by
      rw [Scheme.Pullback.range_fst, Set.mem_preimage, hl]
      exact (hh ▸ hy).map p.continuous
    rw [hz]
    exact (genericPoint_specializes h').map φ.continuous
  have ha' : φ h ∈ L'.U a := by rw [hh]; exact ha
  have hza : z ∈ k ⁻¹ᵁ φ ⁻¹ᵁ L'.U a := (hg _ specializes_rfl).mem_open (L'.U a).isOpen ha'
  rw [← hh]
  exact extAt_of_generic _ φ k ψ hψ _ _ _ le_rfl (hW _) hst z hza h ha' hg
end GlobalTheory.PolExtend
