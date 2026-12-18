-- Prove2me | solution 1 for GlobalTheory.ThKTorus.frameMajorant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T02:18:02.728784+00:00
-- url     : https://prove2.me/submissions/11ddd1eb-91cb-4164-bb1c-03eeb84d92c5

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_f5.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairFrameBlockEigenRelationStatement
import Definitions.hex_e6.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationCompactSetBoundStatement
import Definitions.hex_95.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockScaledNormDecayStatement
import Definitions.hex_bc.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockScaledIntegralOfLocalStatement
import Definitions.hex_ce.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFrameModelVacuum
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_69.hex_ca.Thm_GlobalTheory_T_block_scaled_integral_of_local
import Theorems.hex_ff.hex_1f.Thm_GlobalTheory_T_block_scaled_norm_decay
import Theorems.hex_97.hex_99.Thm_GlobalTheory_T_evaluation_compact_set_bound
import Theorems.hex_7e.hex_b1.Thm_GlobalTheory_T_pair_frame_block_eigen_relation
import Theorems.hex_d1.hex_fd.Thm_GlobalTheory_ThKTorus_majW_nonneg
import Theorems.hex_56.hex_58.Thm_GlobalTheory_ThetaUnfold_unfold
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
open GlobalTheory GlobalTheory.ThKTorus
namespace GlobalTheory.ThKTorus
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ),
    IsPair B M χX χW om r s r' s' → ∀ (q : ℕ) (x y : Fin q → Fin n → E), IsFrameU σ X.J x y →
    ∀ (M₁ : Model σ X W) (blk : Fin q → Finset (Fin n × Fin d)) (e : Fn F n d →ₗ[ℂ] Fn F n d),
    M₁.IsGood B.ψ → IsFrameCo σ X.J W.J x y M₁.co blk → IsEv B M M₁ 1 1 ∅ e →
    ∀ Cc : Set (UA σ X.J), IsCompact Cc → ∀ c : ℝ, 0 < c → ∀ φ ∈ SB (Fin n × Fin d → Af F),
    ∃ A : ℕ, ∀ N : ℕ, ∃ (C : ℝ) (k : ℕ), ∀ (f : SInf F (Fin n × Fin d)) (t : Fin q → ℝ) (a κ : UA σ X.J) (h : UA σ W.J),
      (∀ i, c ≤ t i) → IsTorusU x y t a → κ ∈ Cc → ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ C * (ht h : ℝ) ^ k ∧
        ∀ ξ : Fin n × Fin d → F, ‖e (om (a * κ, h) (pureA F f φ)) (fun j => algebraMap F (AF F) (ξ j))‖ ≤
          C * semK (Fin n × Fin d) k f * (ht h : ℝ) ^ k * majI blk A N m t ξ := by
  intro hKP F E _ _ _ _ _ σ B n d X W M χX χW om r s r' s' hP q x y hxy M₁ blk e hG hco hev Cc hCc c hc φ hφ
  obtain ⟨ex, hex⟩ := GlobalTheory.T.pair_frame_block_eigen_relation hKP F E σ B n d X W M χX χW om r s r' s' hP q x y hxy M₁ blk e hG hco hev φ hφ
  obtain ⟨A, hAex⟩ : ∃ A : ℕ, ∀ i, ex i ≤ A := by
    obtain ⟨A, hA⟩ := exists_nat_ge (∑ i, |ex i|)
    exact ⟨A, fun i => (le_abs_self _).trans
      ((Finset.single_le_sum (fun j _ => abs_nonneg (ex j)) (Finset.mem_univ i)).trans hA)⟩
  refine ⟨A, fun N => ?_⟩
  obtain ⟨Cb, k, hb⟩ := GlobalTheory.T.evaluation_compact_set_bound hKP F E σ B n d X W M χX χW om r s r' s' hP M₁ e hG hev Cc hCc φ hφ ((q + 1) * N)
  obtain ⟨Cm, hCm0, hCm⟩ := GlobalTheory.T.block_scaled_norm_decay F blk hco.1 c hc N
  set Ct : ℝ := ∏ i, c ^ (ex i - A) with hCt
  have hCt0 : 0 ≤ Ct := Finset.prod_nonneg fun i _ => Real.rpow_nonneg hc.le _
  refine ⟨Cb * max 1 (Ct * Cm), k, ?_⟩
  intro f t a κ h htc ha hκ
  have ht0 : ∀ i, 0 < t i := fun i => hc.trans_le (htc i)
  obtain ⟨m, hm1, hmC, hz⟩ := hb f κ h hκ
  have hhk : 0 ≤ (ht h : ℝ) ^ k := pow_nonneg (NNReal.coe_nonneg _) _
  have hCb : 0 < Cb := by
    by_contra hneg
    push_neg at hneg
    have h2 : Cb * (ht h : ℝ) ^ k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hhk
    have h3 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    linarith
  have hmax : 1 ≤ max 1 (Ct * Cm) := le_max_left _ _
  refine ⟨m, hm1, hmC.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCb.le hmax) hhk), fun ξ => ?_⟩
  set z : Fin n × Fin d → AF F := fun j => algebraMap F (AF F) (ξ j) with hzdef
  have h1 := hex t a ht0 ha f κ h z
  have hp : 0 ≤ semK (Fin n × Fin d) k f := apply_nonneg _ _
  by_cases hI : ∀ j, IsIntegral ℤ ((m : F) * ξ j)
  · rw [majI, if_pos hI]
    obtain ⟨hbd, -⟩ := hz (blkScale blk t z)
    have hc' := hCm t htc ξ
    have hprod : (∏ i, t i ^ ex i) ≤ Ct * (∏ i, t i) ^ A := by
      rw [hCt, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod (fun i _ => Real.rpow_nonneg (ht0 i).le _) (fun i _ => ?_)
      have e1 : t i ^ ex i = t i ^ (ex i - A) * t i ^ (A : ℝ) := by
        rw [← Real.rpow_add (ht0 i)]; ring_nf
      rw [e1, Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hc (htc i) (by linarith [hAex i])) (pow_nonneg (ht0 i).le _)
    have hW := majW_nonneg blk A N t ξ (fun i => (ht0 i).le)
    have hT : 0 ≤ (∏ i, t i) ^ A := pow_nonneg (Finset.prod_nonneg fun i _ => (ht0 i).le) _
    calc _ ≤ (∏ i, t i ^ ex i) * ‖e (om (κ, h) (pureA F f φ)) (blkScale blk t z)‖ := h1
      _ ≤ (Ct * (∏ i, t i) ^ A) * (Cb * semK (Fin n × Fin d) k f * (ht h : ℝ) ^ k *
            ((1 + ∑ j, ∑ w : InfinitePlace F, mixedEmbedding.normAtPlace w (evI F (blkScale blk t z j))) ^ ((q + 1) * N))⁻¹) :=
          mul_le_mul hprod hbd (norm_nonneg _) (mul_nonneg hCt0 hT)
      _ ≤ (Ct * (∏ i, t i) ^ A) * (Cb * semK (Fin n × Fin d) k f * (ht h : ℝ) ^ k *
            (Cm * ((∏ i, (1 + t i * ∑ j ∈ blk i, ∑ w : InfinitePlace F, w (ξ j)) ^ N) *
              (1 + ∑ j, ∑ w : InfinitePlace F, w (ξ j)) ^ N)⁻¹)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc' ?_) (mul_nonneg hCt0 hT)
          exact mul_nonneg (mul_nonneg hCb.le hp) hhk
      _ = Cb * (Ct * Cm) * semK (Fin n × Fin d) k f * (ht h : ℝ) ^ k * majW blk A N t ξ := by
          unfold majW; ring
      _ ≤ Cb * max 1 (Ct * Cm) * semK (Fin n × Fin d) k f * (ht h : ℝ) ^ k * majW blk A N t ξ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hCb.le) hp) hhk) hW
  · have h0 : e (om (κ, h) (pureA F f φ)) (blkScale blk t z) = 0 := by
      by_contra hne
      exact hI fun j => GlobalTheory.T.block_scaled_integral_of_local F blk t m ξ j fun v => (hz _).2 hne j v
    rw [majI, if_neg hI, mul_zero]
    rw [h0, norm_zero, mul_zero] at h1
    exact h1
end GlobalTheory.ThKTorus
