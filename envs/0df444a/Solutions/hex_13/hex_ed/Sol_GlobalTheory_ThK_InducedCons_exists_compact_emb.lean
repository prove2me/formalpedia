-- Prove2me | solution 1 for GlobalTheory.ThK.InducedCons.exists_compact_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:41:11.900475+00:00
-- url     : https://prove2.me/submissions/772c70eb-4519-422a-866b-bf46d2031217

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInd
import Definitions.hex_f8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsParDec
import Definitions.hex_4e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneIsotropicBasis
import Theorems.hex_60.hex_42.Thm_GlobalTheory_ThK_InducedCons_mem_infPts_iff_map
import Theorems.hex_96.hex_18.Thm_GlobalTheory_ThK_InducedCons_levi_map_eq_one
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_80.hex_3f.Thm_GlobalTheory_ThK_GLTwo_IsHypPlane_exists_leviHom
import Theorems.hex_2f.hex_24.Thm_GlobalTheory_ThK_GLTwo_IsHypPlane_levi_unique
import Theorems.hex_48.hex_8a.Thm_GlobalTheory_ThK_GLTwo_continuous_toGAd
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.InducedCons
namespace GlobalTheory.ThK.InducedCons
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (hσ : ∀ x, σ (σ x) = x) (n n₁ : ℕ) (W : Spc F E n) (W₁ : Spc F E n₁) (H : Plane E n n₁), (∀ i j, σ (W.J j i) = -W.J i j) → n = n₁ + 2 →
      form σ W.J H.x H.x = 0 → form σ W.J H.y H.y = 0 → form σ W.J H.x H.y = 1 →
      (∀ u, form σ W.J (H.ι *ᵥ u) H.x = 0 ∧ form σ W.J (H.ι *ᵥ u) H.y = 0) → H.ιᵀ * W.J * H.ι.map σ = W₁.J →
      ∀ (c₀ : E) (hc₀ : c₀ ≠ 0), IsHermND σ (c₀ • W₁.J.map σ) → IsHermND σ (c₀ • W.J.map σ) →
      ∀ M : UA σ W₁.J → UA σ W.J, Continuous M → (∀ h₁, IsLevi (W₁ := W₁) H 1 h₁ (M h₁)) →
      ∀ K₁ : Subgroup (GAd σ (c₀ • W₁.J.map σ)), K₁ ≤ infPts σ (c₀ • W₁.J.map σ) → IsCompact (K₁ : Set (GAd σ (c₀ • W₁.J.map σ))) →
      ∃ K : Subgroup (GAd σ (c₀ • W.J.map σ)), K ≤ infPts σ (c₀ • W.J.map σ) ∧ IsCompact (K : Set (GAd σ (c₀ • W.J.map σ))) ∧
        ∀ y ∈ K₁, GlobalTheory.ThK.CuspTransfer.emb hσ W W₁ hc₀ M y ∈ K := by
  intro F E _ _ _ _ _ σ _ hσ n n₁ W W₁ H hsk hn hxx hyy hxy hperp hgram c₀ hc₀ hW₁ _ M hMc hM K₁ hK₁ hK₁c
  have h : GlobalTheory.ThK.GLTwo.IsHypPlane σ H W W₁ := ⟨hn, hxx, hyy, hxy, hperp, hgram⟩
  have hd : W₁.J.det ≠ 0 := fun h0 => hW₁.2 (by
    have e : (W₁.J.map σ).det = (σ : E →+* E) W₁.J.det := by rw [RingHom.map_det]; rfl
    rw [Matrix.det_smul, e, h0, map_zero, mul_zero])
  obtain ⟨M', hM'c, hM', -⟩ := h.exists_leviHom hσ hsk hd
  have hMM : ∀ a, M a = M' a := fun a => h.levi_unique hσ hsk hd (hM a) (hM' a)
  let ψ : GAd σ (c₀ • W₁.J.map σ) →* GAd σ (c₀ • W.J.map σ) :=
    (GlobalTheory.ThK.SquareIntegrability.toGAd hσ W.J hc₀).toMonoidHom.comp
      (M'.comp (GlobalTheory.ThK.SquareIntegrability.toGAd hσ W₁.J hc₀).symm.toMonoidHom)
  have hψ : ∀ y, ψ y = GlobalTheory.ThK.SquareIntegrability.toGAd hσ W.J hc₀ (M' ((GlobalTheory.ThK.SquareIntegrability.toGAd hσ W₁.J hc₀).symm y)) :=
    fun _ => rfl
  have hψc : Continuous ψ :=
    (GlobalTheory.ThK.GLTwo.continuous_toGAd hσ W.J hc₀).1.comp
      (hM'c.comp (GlobalTheory.ThK.GLTwo.continuous_toGAd hσ W₁.J hc₀).2)
  refine ⟨K₁.map ψ, ?_, ?_, fun y hy => ⟨y, hy, ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [mem_infPts_iff_map, hψ]
    exact levi_map_eq_one hσ h hsk hd _ (hM' _) ((mem_infPts_iff_map σ _ y).1 (hK₁ hy))
  · rw [Subgroup.coe_map]
    exact hK₁c.image hψc
  · rw [hψ, ← hMM]; rfl
end GlobalTheory.ThK.InducedCons
