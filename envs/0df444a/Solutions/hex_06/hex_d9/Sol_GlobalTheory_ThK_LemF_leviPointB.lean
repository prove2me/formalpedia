-- Prove2me | solution 1 for GlobalTheory.ThK.LemF.leviPointB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T13:45:31.703525+00:00
-- url     : https://prove2.me/submissions/54ab8143-ae2e-4e2d-8754-b710fedbb08a

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilActionCompatibleStatement
import Definitions.hex_17.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilTranslationActionStatement
import Definitions.hex_dc.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLeviTorusEvaluationStatement
import Definitions.hex_49.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPartOperatorUnitaryCompatible
import Definitions.hex_c6.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingLeviTranslationIdentity
import Definitions.hex_51.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawLocalPartTripleIdentity
import Theorems.hex_ff.hex_bb.Thm_GlobalTheory_ThK_LemF_LeviPoint_mat_inv_mulVec
import Theorems.hex_83.hex_40.Thm_GlobalTheory_ThK_LemF_LeviPoint_shiftB_mul_transpose
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_6b.hex_2e.Thm_Formalism_FourierDecayAlt_P_S6x6_conj_conj
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_d4.hex_ce.Thm_Formalism_L2_Pj_conj_conj
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_0e.hex_75.Thm_GlobalTheory_FinWeil_GamAlg_conj_conj
import Theorems.hex_8e.hex_b8.Thm_GlobalTheory_FixedPrimeNorm_conj_conj
import Theorems.hex_e6.hex_42.Thm_GlobalTheory_GaugeEx_HermMod_conj_conj
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_8a.hex_97.Thm_GlobalTheory_HomDual_conj_conj
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_90.hex_8b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnitaryHeckeCharacterIdele_conj_conj
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_08.hex_38.Thm_GlobalTheory_InertSign_conj_conj
import Theorems.hex_68.hex_3d.Thm_GlobalTheory_LFun_InertChart_conj_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_1d.hex_bd.Thm_GlobalTheory_LocSympl_conj_conj
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_Mem_DetClass_conj_conj
import Theorems.hex_13.hex_f1.Thm_GlobalTheory_Mem_EtaExt_conj_conj
import Theorems.hex_e3.hex_f5.Thm_GlobalTheory_Mem_InfGroup_conj_conj
import Theorems.hex_c2.hex_eb.Thm_GlobalTheory_NormSum_VacMove_conj_conj
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_ab.hex_b5.Thm_GlobalTheory_QNorm_IsQuad_conj_conj
import Theorems.hex_a7.hex_3a.Thm_GlobalTheory_RatRow_conj_conj
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_a2.hex_52.Thm_GlobalTheory_SelfDualLatticeCompare_conj_conj
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4e.hex_4b.Thm_GlobalTheory_T_config_b_levi_torus_evaluation
import Theorems.hex_47.hex_fd.Thm_GlobalTheory_T_local_weil_action_compatible
import Theorems.hex_a1.hex_be.Thm_GlobalTheory_T_local_weil_translation_action
import Theorems.hex_92.hex_d0.Thm_GlobalTheory_T_theta_action_exists
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_24.hex_20.Thm_GlobalTheory_ThK_Adapt_conj_conj
import Theorems.hex_78.hex_ea.Thm_GlobalTheory_ThK_Inhab_conj_conj
import Theorems.hex_0b.hex_ea.Thm_GlobalTheory_ThK_LemF_LocPartLaw_locPart_law
import Theorems.hex_3a.hex_10.Thm_GlobalTheory_ThK_acts_locOp_om
import Theorems.hex_38.hex_0a.Thm_GlobalTheory_ThK_at_partFin
import Theorems.hex_35.hex_27.Thm_GlobalTheory_ThK_locOp_mem
import Theorems.hex_84.hex_10.Thm_GlobalTheory_TraceDualFamily_conj_conj
import Theorems.hex_04.hex_61.Thm_P2M_GlobalTheory_ThK_Inhab_pairV__320446c4615b
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_f3.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_TraceIntegralBasis_conj_conj
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.LemF.LeviPoint
namespace GlobalTheory.ThK.LemF
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ)
    (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ e', IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' → ∀ ei' ev', IsLocPart G.M' G₁.M' e' ei' ev' →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ (v : Pl F) (t : (AE F E)ˣ) (h₁ : UA σ G₁.W.J) (m : UA σ G.W.J), IsLevi H' t h₁ m → m ∈ UAt σ G.W (evFin F v) →
      h₁ ∈ UAt σ G₁.W (evFin F v) → ∀ k ∈ UAt σ G.V' (evFin F v), ∀ l : (AE F E)ˣ,
      ∀ φ ∈ SB (Fin (b + 2) × Fin (a + (b + 2)) → Fv F v),
        ev' v (locOp v (G.M'.co.rho B.ψ (partFin v (shiftB σ H H' l))) (locOp v (om' (k, 1)) (locOp v (om' (1, m)) φ))) =
          fac X.α ((b : ℝ) / 2) t • locOp v (om₁' (1, h₁)) (ev' v (locOp v (G.M'.co.rho B.ψ
            (partFin v (shiftB σ H H' (l * Units.map (cA σ : AE F E →* AE F E) t⁻¹)))) (locOp v (om' (k, 1)) φ))) := by
  intro hPr F E _ _ _ _ _ σ B a b G G₁ H H' cfg e' hev ei' ev' hloc X om om' om₁ om₁' T T₁ v t h₁ m hL hmv hh₁v k hk l φ hφ
  have hA : ActsEx := GlobalTheory.T.theta_action_exists hPr
  have P' := GlobalTheory.ThK.Inhab.pairV' T
  have P₁' := GlobalTheory.ThK.Inhab.pairV' T₁
  have hσ : ∀ x, σ (σ x) = x := GlobalTheory.ThK.Inhab.conj_conj T.base.cm
  have hlaw : ∀ Φ ∈ schA F (Fin (b + 2) × Fin (a + (b + 2))),
      e' (om' (1, m) Φ) = fac X.α ((b : ℝ) / 2) t • om₁' (1, h₁) (e' Φ) := by
    intro Φ hΦ
    have h := GlobalTheory.T.config_b_levi_torus_evaluation hPr F E σ B a b G G₁ H H' cfg e' hev X om om' om₁ om₁' T T₁ t h₁ m hL 1 (one_mem _) Φ hΦ
    rw [one_mul] at h
    exact h
  have hevB : ∀ ψ ∈ SB (Fin (b + 2) × Fin (a + (b + 2)) → Fv F v),
      ev' v (locOp v (om' (1, m)) ψ) = fac X.α ((b : ℝ) / 2) t • locOp v (om₁' (1, h₁)) (ev' v ψ) := by
    intro ψ hψ
    have hψ₁ : ev' v ψ ∈ SB (Fin b × Fin (a + b) → Fv F v) := by
      rw [← (hloc.2.1 v).2]
      exact Submodule.mem_map_of_mem hψ
    exact GlobalTheory.ThK.LemF.LocPartLaw.locPart_law B G.M' G₁.M' T.geo.hM' T₁.geo.hM' e' ei' ev' hloc v (om' (1, m)) (om₁' (1, h₁)) _ hlaw ψ
      (locOp v (om' (1, m)) ψ) (locOp v (om₁' (1, h₁)) (ev' v ψ)) hψ (locOp_mem _ _ _) (locOp_mem _ _ _)
      (acts_locOp_om hA P' (UAtSub σ G.V' (evFin F v)).one_mem hmv hψ)
      (acts_locOp_om hA P₁' (UAtSub σ G₁.V' (evFin F v)).one_mem hh₁v hψ₁)
  rw [GlobalTheory.T.local_weil_action_compatible hPr F E σ B _ _ G.V' G.W G.M' _ _ om' _ _ _ _ P' v k m hk hmv φ hφ]
  rw [GlobalTheory.T.local_weil_translation_action hPr F E σ B _ _ G.V' G.W G.M' _ _ om' _ _ _ _ P' v m hmv _ (at_partFin v _) _ (locOp_mem _ _ _)]
  rw [partFin, Matrix.smul_mul, shiftB_mul_transpose hσ H H' l t⁻¹ _ (mat_inv_mulVec m t _ hL.1), ← partFin]
  exact hevB _ (locOp_mem _ _ _)
end GlobalTheory.ThK.LemF
