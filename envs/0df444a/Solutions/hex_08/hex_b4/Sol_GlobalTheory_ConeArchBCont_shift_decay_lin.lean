-- Prove2me | solution 1 for GlobalTheory.ConeArchBCont.shift_decay_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:25:10.610631+00:00
-- url     : https://prove2.me/submissions/86d12c0a-d71f-49aa-841e-86431a6801d2

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_1d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactZeroInf
import Definitions.hex_78.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerGlobalEval
import Definitions.hex_11.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeminormWeylAlg
import Definitions.hex_a0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzValuedIntegralLinear
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecay
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_c9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartProduct
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartz
import Definitions.hex_10.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExists
import Definitions.hex_f3.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerLocalPartConfigBFirst
import Theorems.hex_6e.hex_e8.Thm_GlobalTheory_ConeArchBCont_exists_bound_of_pointwise
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_0e.hex_62.Thm_GlobalTheory_ArchWeilCont_continuous_locOpInf_rho
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_7e.hex_66.Thm_GlobalTheory_ConeArchB_locOpInf_rho_eq
import Theorems.hex_65.hex_f3.Thm_GlobalTheory_ConeArchB_shift_decay
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b0.hex_c5.Thm_GlobalTheory_FinWeilO_IsLatRep_cont
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine GlobalTheory.ThK.RealB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ConeArchBCont
open GlobalTheory.ConeArchB GlobalTheory.ArchUniq GlobalTheory.RealWeil
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ConeArchBCont
theorem _root_.solution {B : Base F E} {n d n₁ d₁ r s i₀ i₁ j₀ j₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁}
    {W₁ : Spc F E d₁} {M : Model σ X W} {M₁ : Model σ X₁ W₁} {H : Plane E n n₁} {H' : Plane E d d₁} (hB : B.IsGood σ)
    (hX : X.IsHerm σ B r s) (hH : H.IsAdapted σ B X X₁ i₀ i₁) (hH' : H'.IsAdapted σ B W W₁ j₀ j₁)
    (hM : M.IsGood B.ψ) (hM₁ : M₁.IsGood B.ψ) {e : Fn F n d →ₗ[ℂ] Fn F n₁ d₁} (he : IsEv B M M₁ H.ι H'.ι (isoB H H') e)
    {ei : SInf F (Fin n × Fin d) →L[ℂ] SInf F (Fin n₁ × Fin d₁)} (hei : ∀ f, e (pure f M.vac) = pure (ei f) M₁.vac)
    (a k N : ℕ) : ∃ (s' : Finset (ℕ × ℕ)) (C : ℝ), ∀ (h : SInf F (Fin n × Fin d)) (l : (AE F E)ˣ),
      (1 + ∑ w, ‖piInf (B.emb w) (l : AE F E)‖) ^ N *
          SchwartzMap.seminorm ℂ a k (ei (locOpInf (M.co.rho B.ψ (partInf F (shiftB σ H H' l))) h)) ≤
        C * (s'.sup (schwartzSeminormFamily ℂ (Fin n × Fin d → mixedEmbedding.mixedSpace F) ℂ)) h := by
  have hψ := hB.std
  let L : (AE F E)ˣ → SInf F (Fin n × Fin d) →L[ℂ] SInf F (Fin n × Fin d) := fun l =>
    { toFun := fun f => locOpInf (M.co.rho B.ψ (partInf F (shiftB σ H H' l))) f
      map_add' := fun f g => by
        rw [(locOpInf_rho_eq hψ hM _ (f + g)).2, (locOpInf_rho_eq hψ hM _ f).2, (locOpInf_rho_eq hψ hM _ g).2, map_add]
      map_smul' := fun c f => by
        rw [(locOpInf_rho_eq hψ hM _ (c • f)).2, (locOpInf_rho_eq hψ hM _ f).2, map_smul, RingHom.id_apply]
      cont := GlobalTheory.ArchWeilCont.continuous_locOpInf_rho M.co hψ _ }
  let P : (AE F E)ˣ → ℝ := fun l => 1 + ∑ w, ‖piInf (B.emb w) (l : AE F E)‖
  have hP : ∀ l, 0 < P l := fun l => by positivity
  let A : (AE F E)ˣ → SInf F (Fin n × Fin d) →L[ℂ] SInf F (Fin n₁ × Fin d₁) := fun l =>
    ((P l ^ N : ℝ) : ℂ) • ei.comp (L l)
  have hA : ∀ l h, SchwartzMap.seminorm ℂ a k (A l h) =
      P l ^ N * SchwartzMap.seminorm ℂ a k (ei (locOpInf (M.co.rho B.ψ (partInf F (shiftB σ H H' l))) h)) := by
    intro l h
    change SchwartzMap.seminorm ℂ a k (((P l ^ N : ℝ) : ℂ) • ei (L l h)) = _
    rw [map_smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos (hP l) N)]
    rfl
  obtain ⟨s', C, hC⟩ := exists_bound_of_pointwise A (fun f a' k' => by
    obtain ⟨C, hC⟩ := shift_decay hB hX hH hH' hM hM₁ he hei (T := Unit) (fun _ => f)
      (fun p _ => ⟨p f, fun _ => le_rfl⟩) (SchwartzMap.seminorm ℂ a' k')
      ((schwartz_withSeminorms ℂ _ ℂ).continuous_seminorm (a', k')) N
    refine ⟨C, fun l => ?_⟩
    change SchwartzMap.seminorm ℂ a' k' (((P l ^ N : ℝ) : ℂ) • ei (L l f)) ≤ C
    rw [map_smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos (hP l) N)]
    have h1 := hC () l
    change SchwartzMap.seminorm ℂ a' k' (ei (L l f)) ≤ C / P l ^ N at h1
    rw [le_div_iff₀ (pow_pos (hP l) N)] at h1
    linarith) a k
  exact ⟨s', C, fun h l => (hA l h).symm.le.trans (hC l h)⟩
end GlobalTheory.ConeArchBCont
