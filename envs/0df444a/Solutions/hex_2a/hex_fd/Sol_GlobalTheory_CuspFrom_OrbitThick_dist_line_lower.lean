-- Prove2me | solution 1 for GlobalTheory.CuspFrom.OrbitThick.dist_line_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T18:43:01.636577+00:00
-- url     : https://prove2.me/submissions/7d90ad5a-5739-4313-8c0f-41105047d6ad

import Mathlib
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_fc.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantConjugateTransfer
import Definitions.hex_68.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_QuadraticCoefficientForms
import Definitions.hex_86.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowMatMulVec
import Definitions.hex_1a.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianTraceFormVanishing
import Definitions.hex_34.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IntegerApproximationCountHolds
import Definitions.hex_94.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_EventuallyComparable
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Definitions.hex_07.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlowOrbitFirstMinimumOfIsotropicFlowMajorant
import Theorems.hex_53.hex_b9.Thm_GlobalTheory_CuspFrom_OrbitThick_c_pos
import Theorems.hex_31.hex_9d.Thm_GlobalTheory_CuspFrom_OrbitThick_emb_ne_zero
import Theorems.hex_3f.hex_b9.Thm_GlobalTheory_CuspFrom_OrbitThick_emb_smul
import Theorems.hex_a3.hex_7f.Thm_GlobalTheory_CuspFrom_OrbitThick_emb_sub
import Theorems.hex_cb.hex_76.Thm_GlobalTheory_CuspFrom_OrbitThick_maj_sub_smul
import Theorems.hex_f6.hex_37.Thm_GlobalTheory_CuspFrom_OrbitThick_finite_of_maj_le
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_a1.hex_46.Thm_GlobalTheory_UT_SmallPoint_coef_zero
import Theorems.hex_1d.hex_5d.Thm_GlobalTheory_UT_WeightValue_coef_zero
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_8d.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_maj_pos
import Theorems.hex_4a.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantConjugateTransfer_maj_nonneg
import Theorems.hex_9d.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantFamilyNorms_c_pos
import Theorems.hex_b7.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_FD_QuadraticCoefficientForms_card_Psi_pos
import Theorems.hex_a3.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_FD_QuadraticCoefficientForms_coef_zero
import Theorems.hex_1b.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_FD_QuadraticLatticeForms_c_pos
import Theorems.hex_20.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_FD_TwoSidedBoostBounds_c_pos
import Theorems.hex_02.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_FD_emb_ne_zero
import Theorems.hex_16.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_FD_integerApproximationCount_holds
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CuspFrom
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.CuspFrom GlobalTheory.CuspFrom.OrbitThick
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace GlobalTheory.CuspFrom.OrbitThick
theorem _root_.solution {x : Frame X.Ψ r} (hx : x ∈ X.dom) {ξ : Fin r → E} (hξ : ξ ∈ X.Λ) (hξ0 : ξ ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ X.Λ, (∀ e : E, v ≠ e • ξ) → ∀ a : X.Ψ → ℂ,
      δ ≤ ∑ τ, X.c τ * X.maj x τ (Data.emb τ.1 v - a τ • Data.emb τ.1 ξ) := by
  have hne : Nonempty X.Ψ := Fintype.card_pos_iff.mp (QuadraticCoefficientForms.card_Psi_pos X)
  obtain ⟨τ0⟩ := hne
  set ρ : ℝ := 2 * (fdeg E : ℝ) ^ 2 * rdE E with hρ
  let A : X.Ψ → (Fin r → E) → ℂ := fun τ w => X.Hf x τ (Data.emb τ.1 w) (Data.emb τ.1 ξ) /
    X.Hf x τ (Data.emb τ.1 ξ) (Data.emb τ.1 ξ)
  let m : X.Ψ → (Fin r → E) → ℝ := fun τ w => X.maj x τ (Data.emb τ.1 w - A τ w • Data.emb τ.1 ξ)
  have hP : ∀ τ w b, X.maj x τ (Data.emb τ.1 w - b • Data.emb τ.1 ξ) =
      m τ w + ‖A τ w - b‖ ^ 2 * X.maj x τ (Data.emb τ.1 ξ) := fun τ w b =>
    maj_sub_smul X hx τ _ (emb_ne_zero τ.1 hξ0) b
  have hm : ∀ τ w b, m τ w ≤ X.maj x τ (Data.emb τ.1 w - b • Data.emb τ.1 ξ) := fun τ w b => by
    rw [hP]
    have := MajorantConjugateTransfer.maj_nonneg X hx τ (Data.emb τ.1 ξ)
    have : 0 ≤ ‖A τ w - b‖ ^ 2 * X.maj x τ (Data.emb τ.1 ξ) := by positivity
    linarith
  set F : Set (Fin r → E) := {w | (w ∈ X.Λ ∧ ∀ τ, X.maj x τ (Data.emb τ.1 w) ≤
    1 / X.c τ + ρ ^ 2 * X.maj x τ (Data.emb τ.1 ξ)) ∧ ∀ e : E, w ≠ e • ξ} with hF
  have hFf : F.Finite := (finite_of_maj_le X hx _).subset fun w hw => hw.1
  have hpos : ∀ t ∈ m τ0 '' F, (0 : ℝ) < id t := by
    rintro _ ⟨w, hw, rfl⟩
    refine X.maj_pos hx τ0 fun h0 => ?_
    refine one_ne_zero (QuadraticCoefficientForms.coef_zero hξ0 hw.2 τ0.1 (-A τ0 w) 1 ?_)
    rw [← h0, neg_smul, one_smul]
    abel
  obtain ⟨μ, hμ, hμF⟩ := (hFf.image (m τ0)).isCompact.exists_forall_le' continuousOn_id hpos
  have hc0 := c_pos X τ0
  refine ⟨min 1 (X.c τ0 * μ), lt_min one_pos (mul_pos hc0 hμ), fun v hv hve a => ?_⟩
  have hterm : ∀ τ, X.c τ * m τ v ≤ ∑ τ, X.c τ * X.maj x τ (Data.emb τ.1 v - a τ • Data.emb τ.1 ξ) :=
    fun τ => (mul_le_mul_of_nonneg_left (hm τ v (a τ)) (c_pos X τ).le).trans
      (Finset.single_le_sum (f := fun τ => X.c τ * X.maj x τ (Data.emb τ.1 v - a τ • Data.emb τ.1 ξ))
        (fun τ _ => mul_nonneg (c_pos X τ).le (MajorantConjugateTransfer.maj_nonneg X hx τ _)) (Finset.mem_univ τ))
  rcases le_total 1 (∑ τ, X.c τ * X.maj x τ (Data.emb τ.1 v - a τ • Data.emb τ.1 ξ)) with h1 | h1
  · exact (min_le_left _ _).trans h1
  refine (min_le_right _ _).trans (le_trans ?_ (hterm τ0))
  obtain ⟨α, hα⟩ := (integerApproximationCount_holds r X).1 fun τ => A τ v
  have hw : v - (α : E) • ξ ∈ F := by
    refine ⟨⟨X.Λ.sub_mem hv (X.Λ.smul_mem α hξ), fun τ => ?_⟩, fun e he => hve (e + α) ?_⟩
    · rw [emb_sub, emb_smul, hP]
      have h2 : m τ v ≤ 1 / X.c τ := by
        rw [le_div_iff₀ (c_pos X τ), mul_comm]
        exact (hterm τ).trans h1
      have h3 : ‖A τ v - τ.1 (α : E)‖ ^ 2 ≤ ρ ^ 2 := by
        rw [norm_sub_rev]
        exact pow_le_pow_left₀ (norm_nonneg _) (hα τ) 2
      have := mul_le_mul_of_nonneg_right h3 (MajorantConjugateTransfer.maj_nonneg X hx τ (Data.emb τ.1 ξ))
      linarith
    · rw [add_smul, ← he, sub_add_cancel]
  have h4 : μ ≤ m τ0 (v - (α : E) • ξ) := hμF _ ⟨_, hw, rfl⟩
  have h5 := hm τ0 (v - (α : E) • ξ) (A τ0 v - τ0.1 (α : E))
  have h6 : Data.emb τ0.1 (v - (α : E) • ξ) - (A τ0 v - τ0.1 (α : E)) • Data.emb τ0.1 ξ =
      Data.emb τ0.1 v - A τ0 v • Data.emb τ0.1 ξ := by
    rw [emb_sub, emb_smul, sub_smul]
    abel
  rw [h6] at h5
  exact mul_le_mul_of_nonneg_left (h4.trans h5) hc0.le
end GlobalTheory.CuspFrom.OrbitThick
