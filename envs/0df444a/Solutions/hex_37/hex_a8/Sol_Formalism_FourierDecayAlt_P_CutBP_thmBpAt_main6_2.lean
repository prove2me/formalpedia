-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutBP.thmBpAt_main6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:15:32.606576+00:00
-- url     : https://prove2.me/submissions/72ded436-5be1-4cb6-be5a-8d763e4fadbf

import Definitions.hex_f2.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFDomS
import Definitions.hex_f4.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFFormIdS
import Definitions.hex_b6.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopFormDone
import Definitions.hex_27.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENFMainS
import Definitions.hex_8e.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeibMain
import Definitions.hex_ed.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopPtw
import Definitions.hex_c6.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFMainS
import Theorems.hex_8c.hex_97.Thm_Formalism_FourierDecayAlt_P_CutBP_domination_measurability_holds
import Theorems.hex_96.hex_54.Thm_Formalism_FourierDecayAlt_P_CutBP_beta_limit_all_levels_holds
import Theorems.hex_24.hex_f6.Thm_Formalism_FourierDecayAlt_P_CutBP_dominated_L2_operator_bound_holds
import Theorems.hex_c0.hex_39.Thm_Formalism_FourierDecayAlt_P_CutBP_dominated_L2_truncation_bound_holds
import Theorems.hex_81.hex_8d.Thm_Formalism_FourierDecayAlt_P_CutBP_domination_at_zero_holds
import Theorems.hex_e6.hex_93.Thm_Formalism_FourierDecayAlt_P_CutBP_empty_operator_list_holds
import Theorems.hex_5b.hex_e9.Thm_Formalism_FourierDecayAlt_P_CutBP_leibniz_vector_estimate_holds
import Theorems.hex_ad.hex_f3.Thm_Formalism_FourierDecayAlt_P_CutBP_nFCoreNS_of_cut
import Theorems.hex_bd.hex_f7.Thm_Formalism_FourierDecayAlt_P_CutBP_nFTopFormAllS_of
import Theorems.hex_aa.hex_1f.Thm_Formalism_FourierDecayAlt_P_CutBP_nfApxDomAllS_of_cut
import Theorems.hex_10.hex_e7.Thm_Formalism_FourierDecayAlt_P_CutBP_nfDomPtwS_of_cut
import Theorems.hex_0a.hex_e1.Thm_Formalism_FourierDecayAlt_P_CutBP_nfPolFormAllS_of
import Theorems.hex_37.hex_08.Thm_Formalism_FourierDecayAlt_P_CutBP_nfPolQuadAllS_of
import Theorems.hex_1a.hex_62.Thm_Formalism_FourierDecayAlt_P_CutBP_nfTopDomAllS_of_cut
import Theorems.hex_40.hex_e7.Thm_Formalism_FourierDecayAlt_P_CutBP_nfTopIdAllS_of
import Theorems.hex_24.hex_94.Thm_Formalism_FourierDecayAlt_P_CutBP_operator_multiplication_admissible
import Theorems.hex_79.hex_7f.Thm_Formalism_FourierDecayAlt_P_CutBP_pairing_middle_all_levels_holds
import Theorems.hex_41.hex_6e.Thm_Formalism_FourierDecayAlt_P_CutBP_pairing_pointwise_all_levels_holds
import Theorems.hex_54.hex_ea.Thm_Formalism_FourierDecayAlt_P_CutBP_thmBpAt_main5
import Theorems.hex_dc.hex_5b.Thm_Formalism_FourierDecayAlt_P_CutBP_top_domination_measurable_compact
import Theorems.hex_d7.hex_6c.Thm_Formalism_FourierDecayAlt_P_CutBP_top_middle_all_levels_holds
import Theorems.hex_80.hex_bd.Thm_Formalism_FourierDecayAlt_P_CutBP_top_pointwise_all_levels_holds
import Theorems.hex_8b.hex_b1.Thm_Formalism_FourierDecayAlt_P_CutBP_trace_norm_bound_constant_one
import Theorems.hex_20.hex_8e.Thm_Formalism_FourierDecayAlt_P_CutBP_truncated_supremum_bound_holds
import Theorems.hex_31.hex_c5.Thm_Formalism_FourierDecayAlt_P_CutBP_unfolding_top_term_holds
import Theorems.hex_cb.hex_c6.Thm_Formalism_FourierDecayAlt_P_CutBP_vector_multiplication_holds
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution (hA : P5.ThmPActual) (hT : NFTieHatS) (hH : NFHatProdKBS) (hJC : NFJCutFF) (Cb C₃ CΛ C₀ : ℝ) (hC₃ : 0 ≤ C₃) (hCΛ : 0 ≤ CΛ) (hC₀ : 1 / 2 ≤ C₀) :
    ∃ C₄ c₃ Cc Cc' Cc'' : ℝ, ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
      [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq)
      (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (b Λ A₀ : ℝ) (p₀ : ℕ) (χ nn : ℝ → ℝ) (Y : Finset ℝ) (K N : ℕ),
      3 ≤ b → 1 ≤ Λ → Λ ≤ b ^ (CΛ * ((2 * P.r + 2 : ℕ) : ℝ)) → 1 ≤ TBB.Tq p →
      (p₀ : ℝ) ≤ C₀ * (3 * ((P.r : ℝ) + 1)) + 1 →
      3 ≤ K → (P.r + 1) * K ≤ N → C6.IsCut0 χ → (∀ y, 0 < nn y) →
      KB.InDDplus2 P p.l0 p.T.base Cb p.Θ → B.CkOn ⊤ (B.GV P.k P.r) f → (∀ m : ℕ, B.InCC A₀ m f) →
      B.JF p.T.base f ∈ FFKB p →
      c₃ * ((P.r : ℝ) + 1) ^ 2 * ((P.r : ℝ) * ((2 * P.r + P.k + 1 : ℕ) : ℝ) + 1) ≤
        A₀ - (((2 * P.r + 2) * p₀ : ℕ) : ℝ) →
      Cc * ((P.r : ℝ) + 1) ^ 4 * ((N : ℝ) * (2 * (P.r : ℝ) + P.k + 1) ^ 2 + (2 * (P.r : ℝ) + P.k + 1) ^ 3) ≤
        A₀ - (((2 * P.r + 2) * p₀ : ℕ) : ℝ) →
      Cc' * ((P.r : ℝ) + 1) ^ 4 * ((N : ℝ) * (2 * (P.r : ℝ) + P.k + 1) ^ 2 + (2 * (P.r : ℝ) + P.k + 1) ^ 3) ≤
        A₀ - (((2 * P.r + 2) * p₀ : ℕ) : ℝ) →
      Cc'' * ((P.r : ℝ) + 1) ^ 4 * ((N : ℝ) * (2 * (P.r : ℝ) + P.k + 1) ^ 2 + (2 * (P.r : ℝ) + P.k + 1) ^ 3) ≤
        A₀ - (((2 * P.r + 2) * p₀ : ℕ) : ℝ) →
      N ≤ 2 * p₀ →
      BigCellDerivativeExpansion p f b C₃ (2 * p₀ + 0) →
      TBBx5.WaveGrid p nn Y Λ K N → TBBx5.LiftGrid p nn Y Λ K N →
      (∀ ε : ℝ, 0 < ε → ∀ n : ℕ, TBB.BlockGrowthBound p nn
        (apx (D.cutF p.T.base χ (TBBx4.fpm p f (fun _ => ContinuousLinearMap.id ℂ Wq) p₀) ε) n) Y K N) →
      LimBd p nn (TBBx4.fpm p f (fun _ => ContinuousLinearMap.id ℂ Wq) p₀) Y N →
      TBB.ThmBpAt p f b C₄ 0 p₀ := by

  have hTM : TopDMeasCpt := Formalism.FourierDecayAlt.P.CutBP.top_domination_measurable_compact

  have hCore : NFCoreNS := Formalism.FourierDecayAlt.P.CutBP.nFCoreNS_of_cut Formalism.FourierDecayAlt.P.CutBP.leibniz_vector_estimate_holds hT hH Formalism.FourierDecayAlt.P.CutBP.trace_norm_bound_constant_one Formalism.FourierDecayAlt.P.CutBP.operator_multiplication_admissible
  have hDP : NFDomPtwS := Formalism.FourierDecayAlt.P.CutBP.nfDomPtwS_of_cut Formalism.FourierDecayAlt.P.CutBP.unfolding_top_term_holds Formalism.FourierDecayAlt.P.CutBP.vector_multiplication_holds Formalism.FourierDecayAlt.P.CutBP.truncated_supremum_bound_holds
    Formalism.FourierDecayAlt.P.CutBP.leibniz_vector_estimate_holds hCore Formalism.FourierDecayAlt.P.CutBP.empty_operator_list_holds
  have hApx : NFApxDomAllS := Formalism.FourierDecayAlt.P.CutBP.nfApxDomAllS_of_cut Formalism.FourierDecayAlt.P.CutBP.domination_at_zero_holds hDP Formalism.FourierDecayAlt.P.CutBP.dominated_L2_truncation_bound_holds
  have hForm : NFTopFormAllS := Formalism.FourierDecayAlt.P.CutBP.nFTopFormAllS_of hTM hApx
  have hDom : NFTopDomAllS := Formalism.FourierDecayAlt.P.CutBP.nfTopDomAllS_of_cut Formalism.FourierDecayAlt.P.CutBP.domination_at_zero_holds hDP Formalism.FourierDecayAlt.P.CutBP.dominated_L2_operator_bound_holds domination_measurability_holds

  have hPQ : NFPolQuadAllS := Formalism.FourierDecayAlt.P.CutBP.nfPolQuadAllS_of hTM hApx
  have hPF : NFPolFormAllS := Formalism.FourierDecayAlt.P.CutBP.nfPolFormAllS_of hPQ Formalism.FourierDecayAlt.P.CutBP.pairing_middle_all_levels_holds Formalism.FourierDecayAlt.P.CutBP.top_middle_all_levels_holds
  have hId : NFTopIdAllS := Formalism.FourierDecayAlt.P.CutBP.nfTopIdAllS_of hA hDom hPF Formalism.FourierDecayAlt.P.CutBP.pairing_pointwise_all_levels_holds Formalism.FourierDecayAlt.P.CutBP.beta_limit_all_levels_holds
  exact Formalism.FourierDecayAlt.P.CutBP.thmBpAt_main5 hA hForm Formalism.FourierDecayAlt.P.CutBP.top_pointwise_all_levels_holds hDom hId hJC Cb C₃ CΛ C₀ hC₃ hCΛ hC₀
end Formalism.FourierDecayAlt.P.CutBP
