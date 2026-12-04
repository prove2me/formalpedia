-- Prove2me | solution 1 for GlobalTheory.ZM.EmbField.exists_emb_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:01:32.565487+00:00
-- url     : https://prove2.me/submissions/f2732bef-2128-42d5-91b8-72d1d8599743

import Mathlib
import Definitions.hex_7b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DenseOfDenseP
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_61.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjectiveRepresentationPullbackCoordinates
import Definitions.hex_5b.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLocalMultiplicationPullbackThetaEmbeddingI
import Definitions.hex_ea.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapCompRingHomComp
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Definitions.hex_60.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLocalMultiplicationPullbackThetaEmbeddingStatement
import Definitions.hex_6c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsEmbeddingSectionsOverField
import Theorems.hex_c6.hex_38.Thm_GlobalTheory_ZM_EmbField_exists_section_spMap
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_7e.hex_7f.Thm_GlobalTheory_T_exists_local_multiplicationPullback_theta_embedding
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_56.hex_90.Thm_GlobalTheory_ZM_EmbedLocal_isPullback_whisker
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_1c.hex_fc.Thm_GlobalTheory_ZM_NearBuild_spMap_comp
import Theorems.hex_7c.hex_d5.Thm_GlobalTheory_ZM_ideals_homogeneous
import Theorems.hex_0f.hex_c3.Thm_GlobalTheory_emb_baseChange
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val


section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory.ZM.NearBuild
noncomputable section
namespace GlobalTheory.ZM.EmbField
private theorem projRep_map_of_secCoord_iff {A B σ : Type} [CommRing A] [CommRing B]
    (ψ : A →+* B) (φ : B →+* A) (hψ : spMap ψ ≫ spMap φ = 𝟙 (Sp B))
    {Z Z' : Scheme.{0}} {s : Z ⟶ Sp A} {s' : Z' ⟶ Sp B} (jz : Z' ⟶ Z) [IsIso jz]
    (hjz : jz ≫ s = s' ≫ spMap ψ) {M : LB Z} {M' : LB Z'} {th : σ → M.Sec} {th' : σ → M'.Sec}
    (hM' : M'.IsLB)
    (e : ∀ (T : Type) [CommRing T] (y : Sp T ⟶ Z') (w : σ → T),
      SecCoord M' th' y w ↔ SecCoord M th (y ≫ jz) w)
    {I : Ideal (MvPolynomial σ A)} (h : ProjRep I s M th) :
    ProjRep (I.map (MvPolynomial.map ψ)) s' M' th' := by
  obtain ⟨-, hpt, hex⟩ := h
  have hs' : s' = jz ≫ s ≫ spMap φ := by
    rw [reassoc_of% hjz, hψ, Category.comp_id]
  have hcomp : ∀ (T : Type) [CommRing T] (β : B →+* T), spMap β ≫ spMap ψ = spMap (β.comp ψ) := by
    intro T _ β
    exact (spMap_comp β ψ).symm
  have hker : ∀ (T : Type) [CommRing T] (β : B →+* T) (v : σ → T),
      (∀ F ∈ I, MvPolynomial.eval₂ (β.comp ψ) v F = 0) →
        ∀ F ∈ I.map (MvPolynomial.map ψ), MvPolynomial.eval₂ β v F = 0 := by
    intro T _ β v hv F hF
    have hle : I.map (MvPolynomial.map ψ) ≤ RingHom.ker (MvPolynomial.eval₂Hom β v) := by
      refine Ideal.map_le_iff_le_comap.2 fun G hG => ?_
      simp only [Ideal.mem_comap, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map]
      exact hv G hG
    simpa [RingHom.mem_ker] using hle hF
  refine ⟨hM', fun T _ β x v hx hc => ?_, fun T _ β v hv hI => ?_⟩
  · have hx' : (x ≫ jz) ≫ s = spMap (β.comp ψ) := by
      rw [Category.assoc, hjz, ← Category.assoc, hx, hcomp]
    obtain ⟨hspan, hzero⟩ := hpt T (β.comp ψ) (x ≫ jz) v hx' ((e T x v).1 hc)
    exact ⟨hspan, hker T β v hzero⟩
  · have hI' : ∀ F ∈ I, MvPolynomial.eval₂ (β.comp ψ) v F = 0 := by
      intro F hF
      rw [← MvPolynomial.eval₂_map]
      exact hI _ (Ideal.mem_map_of_mem _ hF)
    obtain ⟨x₀, ⟨hx₀, hc₀⟩, hu⟩ := hex T (β.comp ψ) v hv hI'
    refine ⟨x₀ ≫ inv jz, ⟨?_, ?_⟩, fun y hy => ?_⟩
    · simp only [hs', Category.assoc, IsIso.inv_hom_id_assoc]
      rw [← Category.assoc, hx₀, ← hcomp, Category.assoc, hψ, Category.comp_id]
    · exact (e T _ v).2 (by rwa [Category.assoc, IsIso.inv_hom_id, Category.comp_id])
    · have hyx : y ≫ jz = x₀ :=
        hu _ ⟨by rw [Category.assoc, hjz, ← Category.assoc, hy.1, hcomp], (e T y v).1 hy.2⟩
      rw [← hyx, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
end GlobalTheory.ZM.EmbField
end
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory.ZM.NearBuild
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.EmbField
namespace GlobalTheory.ZM.EmbField
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (o : Type) [CommRing o] (g N' : ℕ) (J : Type) (b : TBase o (N' ^ 2)) (K : Type) [Field K] (s : Sp K ⟶ Sp o) (t : TObj g (N' ^ 2) J b s) (m : ℕ) (w : Ix g (N' ^ 2) → K), m ^ 2 ∣ N' → 2 ≤ m → t.HasTh (𝟙 _) w → ∃ (σ : Ix g (N' ^ 2) → LB.Sec (Out.LPow t.A t.L ((m : ℤ) ^ 2) (Over.mk (𝟙 _)))), t.Emb m (Over.mk (𝟙 _)) σ ∧ ProjRep (idealOf (fst (Over.mk (𝟙 (Sp K))) t.A).left _ σ (𝟙 _)) (fst (Over.mk (𝟙 (Sp K))) t.A).left _ σ := by
  intro hL hL2 o _ g N' J b K _ s t m w hm h2 hth
  have hLB : (Out.LPow t.A t.L ((m : ℤ) ^ 2) (Over.mk (𝟙 (Sp K)))).IsLB := by
    exact ReciprocityTheory.ChartRestriction.G.DVR.linComb_isLB _ t.isLB _ _
  obtain ⟨R', _, φ, σ, hφ, hp, hE, hP⟩ :=
    GlobalTheory.T.exists_local_multiplicationPullback_theta_embedding hL hL2 o g N' J b (Sp K) s t m K (𝟙 _) w hm h2 hth (default : PrimeSpectrum K)
  obtain ⟨ψ, hψ⟩ := exists_section_spMap φ hφ _ hp
  let h : Over.mk (𝟙 (Sp K)) ⟶ Over.mk (spMap φ ≫ 𝟙 (Sp K)) := Over.homMk (spMap ψ) (by simpa using hψ)
  have hA1 : IsAffine (Over.mk (spMap φ ≫ 𝟙 (Sp K))).left :=
    show IsAffine (Spec (CommRingCat.of R')) from inferInstance
  have hA2 : IsAffine (Over.mk (𝟙 (Sp K))).left :=
    show IsAffine (Spec (CommRingCat.of K)) from inferInstance
  obtain ⟨σ', hE', hc⟩ := GlobalTheory.emb_baseChange hL2 o g N' J b (Sp K) s t m _ _ h σ hA1 hA2 hE
  refine ⟨σ', hE', ?_⟩
  have : IsIso (spMap φ) := by
    obtain ⟨a, -⟩ := hp
    exact (isIso_iff_isOpenImmersion_and_surjective _).2
      ⟨hφ, ⟨fun q => ⟨a, Subsingleton.elim (α := PrimeSpectrum K) _ _⟩⟩⟩
  have : IsIso (spMap ψ ≫ spMap φ) := by rw [hψ]; infer_instance
  have : IsIso (spMap ψ) := IsIso.of_isIso_comp_right (spMap ψ) (spMap φ)
  have : IsIso ((Over.forget (Sp K)).map h) := show IsIso (spMap ψ) from inferInstance
  have : IsIso h := isIso_of_reflects_iso h (Over.forget (Sp K))
  have : IsIso (h ▷ t.A).left := show IsIso ((Over.forget (Sp K)).map (h ▷ t.A)) from inferInstance
  have hsq := (GlobalTheory.EmbPull.isPullback_whisker t.A h).w
  have hP' := projRep_map_of_secCoord_iff ψ φ hψ (h ▷ t.A).left hsq hLB hc hP
  exact ideals_homogeneous.2.2 K _ _ _ _ _ _ hP'
end GlobalTheory.ZM.EmbField
