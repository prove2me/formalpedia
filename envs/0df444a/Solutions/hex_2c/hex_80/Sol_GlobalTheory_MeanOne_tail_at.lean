-- Prove2me | solution 1 for GlobalTheory.MeanOne.tail_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:25:39.790492+00:00
-- url     : https://prove2.me/submissions/06737e2a-f338-4963-b412-6a16394efe50

import Mathlib
import Definitions.hex_ca.hex_04.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadCount
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_a3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeMeanOfInputs
import Definitions.hex_4c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreePrimeRemoval
import Definitions.hex_10.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitFamilyChangeFormula
import Definitions.hex_23.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundFromExactAsymptotic
import Definitions.hex_e5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantDivisorBound
import Definitions.hex_79.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorAlgebraicStatement
import Definitions.hex_4f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeEqualitySlopeMean
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_0f.hex_b8.Thm_GlobalTheory_T_kappa_hook_bound
import Theorems.hex_8f.hex_ec.Thm_GlobalTheory_TailBound_abs_kap_chLie_le
import Theorems.hex_55.hex_c1.Thm_GlobalTheory_TailBound_abs_term_le
import Theorems.hex_b6.hex_f6.Thm_GlobalTheory_TailBound_big_b0_lower_bound
import Theorems.hex_13.hex_ac.Thm_GlobalTheory_TailBound_spread_spec
import Theorems.hex_77.hex_3e.Thm_GlobalTheory_TailBound_sum_tsum_abs_le
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ba.hex_95.Thm_GlobalTheory_sum_log_div_sq_primes_tail
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory.CovHt (DeRhamMinusHodgeTateGoodPrimesAt DeRhamHodgeTateDifferenceKilledAt)
noncomputable section
open GlobalTheory GlobalTheory.MeanOne
open Finset GlobalTheory.FlagHook GlobalTheory.TailBound
namespace GlobalTheory.MeanOne
theorem _root_.solution (D : D7) (Y : ShimX D.what₂.Tau) (h10 : Propor Y) : TailAt Y (8 * Real.log 4) := by
  have hc : ∀ Q, Y.chern Q = Y.vol * degFl D.what₂.Tau Y.N Q := h10
  intro u g hW Qs hQ hdec B
  obtain ⟨hg, hreg, -, hsep⟩ := hW
  obtain ⟨hH, hB⟩ := big_b0_lower_bound Y u g hg
  have hN : (2 : ℝ) ≤ Y.N := by
    have h1 := Y.j_pos
    have h2 := Y.j_lt
    exact_mod_cast (by omega : 2 ≤ Y.N)
  have hB16 : 16 ≤ bigB0 Y u g := by nlinarith
  generalize bigB0 Y u g = B0 at hB hB16 ⊢
  have hdec' : IsDecomp u Qs := ⟨hQ, hdec⟩
  have hne : ∀ τ a b, a ≠ b → u τ a ≠ u τ b := fun τ a b hab => by
    rcases lt_or_gt_of_ne hab with h | h
    · exact (hreg τ a b h).ne'
    · exact (hreg τ b a h).ne
  set U : D.what₂.Tau → ℝ := fun τ => (⨆ i, u τ i) - ⨅ i, u τ i with hU
  have hU0 : ∀ τ, 0 ≤ U τ := fun τ => (spread_spec Y u τ).2.1
  have hkap : ∀ τ k, 2 ≤ k → k ≤ Y.N → ∀ τ' i, inSmall Y i →
      |GlobalTheory.FlagHook.kap u k (X (τ', i) ^ (k - 1)) (Qs τ k)| ≤ U τ * (B0 / 2) ^ (k - 1) := by
    intro τ k hk hkN τ' i hi
    refine (GlobalTheory.T.kappa_hook_bound _ Y.N u Qs g (U τ) τ τ' i k hg hne hdec' hk hkN (spread_spec Y u τ).1
      (fun a ha => hsep τ' i a hi (Ne.symm ha))).trans ?_
    have h1 : U τ / g ≤ 2 * (supAbs Y u / g) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (spread_spec Y u τ).2.2 hg.le
    have h2 : 0 ≤ U τ / g := div_nonneg (hU0 τ) hg.le
    have h3 : (2 * ((Y.N : ℝ) * (1 + U τ / g))) ^ (k - 1) ≤ (B0 / 2) ^ (k - 1) := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      nlinarith
    have h4 : (2 : ℝ) ^ (k - 1) / (k.factorial : ℝ) ≤ 2 ^ (k - 1) :=
      div_le_self (by positivity) (by exact_mod_cast k.factorial_pos)
    have h5 := hU0 τ
    calc _ ≤ 2 ^ (k - 1) * U τ * ((Y.N : ℝ) * (1 + U τ / g)) ^ (k - 1) := by gcongr
      _ = U τ * (2 * ((Y.N : ℝ) * (1 + U τ / g))) ^ (k - 1) := by rw [mul_pow 2]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 h5
  have hSU : 0 ≤ ∑ τ, U τ := sum_nonneg fun τ _ => hU0 τ
  have hc0 : 0 ≤ 2 * B0 * (jS Y : ℝ) * ∑ τ, U τ := by positivity
  calc _ ≤ ∑ p ∈ (Finset.range (B + 1)).filter (fun p : ℕ => p.Prime ∧
        B0 < (p : ℝ) ∧ ¬ p ∣ 2 * dE D ∧ p ∉ Y.lev),
          (2 * B0 * (jS Y : ℝ) * ∑ τ, U τ) * (Real.log p / (p : ℝ) ^ 2) := by
        refine sum_le_sum fun p hp => ?_
        have hp1 : B0 < (p : ℝ) := (mem_filter.1 hp).2.2.1
        have hl : 0 ≤ Real.log p := Real.log_natCast_nonneg p
        calc _ ≤ Real.log p * ∑ τ, 4 * ((jS Y : ℝ) * U τ) * (B0 / 2) / (p : ℝ) ^ 2 := by
              refine mul_le_mul_of_nonneg_left (sum_le_sum fun τ _ => ?_) hl
              refine sum_tsum_abs_le (p : ℝ) (B0 / 2) _ (by linarith) (by linarith) (by linarith)
                (mul_nonneg (Nat.cast_nonneg _) (hU0 τ)) Y.N _ ?_
              intro k hk n
              obtain ⟨hk2, hkN⟩ := mem_Icc.1 hk
              refine (abs_term_le Y hc u k (by omega) _ (by positivity) _ _).trans ?_
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [mul_assoc]
              exact abs_kap_chLie_le Y u k (k - 1) (by omega) _ _ _ (hkap τ k hk2 hkN)
          _ = _ := by
              rw [mul_sum, mul_sum, sum_mul]
              refine sum_congr rfl fun τ _ => ?_
              ring
    _ ≤ (2 * B0 * (jS Y : ℝ) * ∑ τ, U τ) * (4 * Real.log 4 / B0) := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (GlobalTheory.sum_log_div_sq_primes_tail B0 B (by linarith))) hc0
        refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ =>
          div_nonneg (Real.log_natCast_nonneg p) (by positivity)
        intro p hp
        rw [mem_filter] at hp ⊢
        exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
    _ = _ := by
        have : B0 ≠ 0 := by linarith
        field_simp
        ring
end GlobalTheory.MeanOne
