-- Prove2me | solution 1 for PositivityTheory.ThKW.Eta.exists_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:21:37.638754+00:00
-- url     : https://prove2.me/submissions/5fe991b9-e38b-4e5b-ba66-c547905bf44e

import Mathlib
import Definitions.hex_17.hex_d4.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_EtaDef
import Definitions.hex_72.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryHeckeCharacterExtendingBaseCharacte
import Definitions.hex_90.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCongruenceKernelIdeleCharacterTrivialAtInf
import Definitions.hex_f6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTensorCongruenceOfSupportedAtInfinity
import Definitions.hex_93.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfAbstract
import Definitions.hex_19.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitEqNormCompletionTensorOfIsInertAt
import Definitions.hex_24.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFieldCompletionTensorOfIsInertAtStatement
import Definitions.hex_67.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSplitOrInertStatement
import Definitions.hex_33.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormGroupIffEverywhereNorm
import Definitions.hex_20.hex_ad.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_MemSEOfFin
import Theorems.hex_5c.hex_72.Thm_PositivityTheory_ThKW_Eta_sing_self
import Theorems.hex_b9.hex_0f.Thm_PositivityTheory_ThKW_Eta_sing_ne
import Theorems.hex_d6.hex_bd.Thm_PositivityTheory_ThKW_Eta_sing_mul
import Theorems.hex_24.hex_d2.Thm_PositivityTheory_ThKW_Eta_phi_j
import Theorems.hex_0f.hex_76.Thm_PositivityTheory_ThKW_Eta_phi_inc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_25.hex_89.Thm_GlobalTheory_HeckeExtend_incAF_algebraMap
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_f0.hex_0f.Thm_GlobalTheory_LatVac_pair_mul
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_2a.hex_01.Thm_GlobalTheory_SplitDetCharF_evalV_snd_algebraMap
import Theorems.hex_73.hex_67.Thm_GlobalTheory_SplitDetCharF_exists_int_basis
import Theorems.hex_4b.hex_b7.Thm_GlobalTheory_SplitDetCharF_pair_mul
import Theorems.hex_ed.hex_6b.Thm_P2M_GlobalTheory_SplitDetCharF_af_ext__a8c6760a119d
import Theorems.hex_03.hex_a3.Thm_P2M_GlobalTheory_SplitDetCharF_pair_mul__d7788bcd0b7a
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF Formalism.IndefR.LiftF
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HeckeExtend GlobalTheory.HeckeExtend.AtInf GlobalTheory.SplitDetCharF
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.Eta
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.ThKW.Eta
theorem _root_.solution {σ : E →ₐ[F] E} (hcm : IsCMExt F E σ) {v : HeightOneSpectrum (𝓞 F)} (τ : E →ₐ[F] Fv F v) :
    ∃ e, IsSplitIdemF σ e ∧ IsSplitIdemF σ (cAF σ e) ∧ cAF σ (cAF σ e) = e ∧ phi τ e = 1 := by
  obtain ⟨θ, d, hd0, hσθ, hθθ, -⟩ := exists_int_basis hcm
  have hs : τ θ * τ θ = algebraMap F (Fv F v) (d : F) := by rw [← map_mul, hθθ, AlgHom.commutes]
  have hcj : ∀ a, cAF σ (algebraMap (AF F) (AF F ⊗[F] E) a) = algebraMap (AF F) (AF F ⊗[F] E) a :=
    fun a => (cA σ).commutes a
  have hcδ : cAF σ (incAF F E θ) = -incAF F E θ := by
    rw [← map_neg, ← hσθ]; rfl
  have hδ2 : incAF F E θ * incAF F E θ = algebraMap (AF F) (AF F ⊗[F] E) (algebraMap F (AF F) (d : F)) := by
    rw [← map_mul, hθθ, incAF_algebraMap]
  have hd : (2 * (d : F)) ≠ 0 := mul_ne_zero two_ne_zero hd0
  have hH : algebraMap (AF F) (AF F ⊗[F] E) (algebraMap F (AF F) (2 * (d : F))⁻¹) *
      (2 * algebraMap (AF F) (AF F ⊗[F] E) (algebraMap F (AF F) (d : F))) = 1 := by
    have := congrArg ((algebraMap (AF F) (AF F ⊗[F] E)).comp (algebraMap F (AF F))) (inv_mul_cancel₀ hd)
    rw [map_mul, map_mul, map_ofNat, map_one] at this
    exact this
  have hII : algebraMap (AF F) (AF F ⊗[F] E) (pairA F 0 (sing v 1)) * algebraMap (AF F) (AF F ⊗[F] E) (pairA F 0 (sing v 1)) =
      algebraMap (AF F) (AF F ⊗[F] E) (pairA F 0 (sing v 1)) := by
    rw [← map_mul, pair_mul, sing_mul, one_mul]
  have hIS : algebraMap (AF F) (AF F ⊗[F] E) (pairA F 0 (sing v 1)) *
      algebraMap (AF F) (AF F ⊗[F] E) (pairA F 0 (sing v (τ θ))) =
      algebraMap (AF F) (AF F ⊗[F] E) (pairA F 0 (sing v (τ θ))) := by
    rw [← map_mul, pair_mul, sing_mul, one_mul]
  have hSS : algebraMap (AF F) (AF F ⊗[F] E) (pairA F 0 (sing v (τ θ))) *
      algebraMap (AF F) (AF F ⊗[F] E) (pairA F 0 (sing v (τ θ))) =
      algebraMap (AF F) (AF F ⊗[F] E) (pairA F 0 (sing v 1)) *
        algebraMap (AF F) (AF F ⊗[F] E) (algebraMap F (AF F) (d : F)) := by
    rw [← map_mul, ← map_mul, pair_mul, pair_mul', sing_mul, hs]
    congr 2
    refine af_ext' F fun w => ?_
    by_cases h : w = v
    · subst h; rw [map_mul, sing_self, sing_self, one_mul, evalV_snd_algebraMap]
    · rw [map_mul, sing_ne _ h, sing_ne (1 : Fv F v) h, zero_mul]
  have hpl : IsPlaceIdemF F v (pairA F 0 (sing v 1)) := ⟨_, rfl, sing_self v 1, fun w h => sing_ne _ h⟩
  have p1 : phi τ (algebraMap (AF F) (AF F ⊗[F] E) (pairA F 0 (sing v 1))) = 1 := (phi_j τ _).trans (sing_self v 1)
  have p2 : phi τ (algebraMap (AF F) (AF F ⊗[F] E) (pairA F 0 (sing v (τ θ)))) = τ θ :=
    (phi_j τ _).trans (sing_self v _)
  have p3 := congrArg (phi τ) hH
  have p4 := congrArg (phi τ) hδ2
  rw [map_mul, map_mul, map_ofNat, map_one] at p3
  rw [map_mul, phi_inc] at p4
  have c1 := hcj (pairA F 0 (sing v 1))
  have c2 := hcj (pairA F 0 (sing v (τ θ)))
  have c3 := hcj (algebraMap F (AF F) (d : F))
  have c4 := hcj (algebraMap F (AF F) (2 * (d : F))⁻¹)
  have p5 := phi_inc τ θ
  have hI0 : algebraMap (AF F) (AF F ⊗[F] E) (pairA F 0 (sing v 1)) =
    algebraMap (AF F) (AEF F E) (pairA F 0 (sing v 1)) := rfl
  generalize algebraMap (AF F) (AF F ⊗[F] E) (pairA F 0 (sing v (τ θ))) = S at *
  generalize algebraMap (AF F) (AF F ⊗[F] E) (algebraMap F (AF F) (d : F)) = D at *
  generalize algebraMap (AF F) (AF F ⊗[F] E) (algebraMap F (AF F) (2 * (d : F))⁻¹) = H at *
  generalize incAF F E θ = δ at *
  obtain ⟨I, hI⟩ : ∃ I, I = algebraMap (AF F) (AF F ⊗[F] E) (pairA F 0 (sing v 1)) := ⟨_, rfl⟩
  rw [← hI] at hII hIS hSS p1 c1
  obtain ⟨e, he⟩ : ∃ e, e = H * (I * D + S * δ) := ⟨_, rfl⟩
  have hce : cAF σ e = H * (I * D - S * δ) := by
    rw [he, map_mul, map_add, map_mul, map_mul, c1, c2, c3, c4, hcδ]; ring
  have hcc : cAF σ (cAF σ e) = e := by
    rw [hce, he, map_mul, map_sub, map_mul, map_mul, c1, c2, c3, c4, hcδ]; ring
  have h2 : e * cAF σ e = 0 := by
    rw [hce, he]
    linear_combination H * H * D * D * hII - H * H * δ * δ * hSS - H * H * I * D * hδ2
  have h3 : e + cAF σ e = I := by
    rw [hce, he]
    linear_combination I * hH
  have h4 : I * e = e := by
    rw [he]
    linear_combination H * D * hII + H * δ * hIS
  have h1 : e * e = e := by
    linear_combination e * h3 - h2 + h4
  refine ⟨e, ⟨h1, h2, v, _, hpl, h3.trans hI⟩,
    ⟨by rw [← map_mul, h1], by rw [hcc, mul_comm, h2], v, _, hpl, by rw [hcc, add_comm]; exact h3.trans hI⟩, hcc, ?_⟩
  rw [he, map_mul, map_add, map_mul, map_mul, p1, p2, p5]
  linear_combination p3 + phi τ H * p4
end PositivityTheory.ThKW.Eta
