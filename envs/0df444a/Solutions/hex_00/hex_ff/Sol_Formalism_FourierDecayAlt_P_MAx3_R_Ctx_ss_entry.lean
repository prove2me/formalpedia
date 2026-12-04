-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.Ctx.ss_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:47:42.911202+00:00
-- url     : https://prove2.me/submissions/9c24e64b-04bd-4021-84ef-892fa6898d89

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_47.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx3_Wq_pos
import Theorems.hex_7c.hex_c8.Thm_Formalism_FourierDecayAlt_P_MAx3_R_phR_bounds
import Theorems.hex_56.hex_09.Thm_Formalism_FourierDecayAlt_P_MAx3_R_psR_bounds
import Theorems.hex_b2.hex_f8.Thm_Formalism_FourierDecayAlt_P_MAx3_R_tl_mem
import Theorems.hex_f8.hex_58.Thm_Formalism_FourierDecayAlt_P_MAx3_R_tl_length
import Theorems.hex_10.hex_d6.Thm_Formalism_FourierDecayAlt_P_MAx3_R_tl_real
import Theorems.hex_bc.hex_b2.Thm_Formalism_FourierDecayAlt_P_MAx3_R_qp_split
import Theorems.hex_fb.hex_64.Thm_Formalism_FourierDecayAlt_P_MAx3_R_resA_nonneg
import Theorems.hex_ee.hex_8f.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_dist_b
import Theorems.hex_0b.hex_c3.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_resA_nonneg
import Theorems.hex_66.hex_57.Thm_Formalism_FourierDecayAlt_P_MAx3_R_csR_pos
import Theorems.hex_c2.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx3_R_sides
import Theorems.hex_47.hex_c8.Thm_Formalism_FourierDecayAlt_P_MAx3_R_xpoly_up
import Theorems.hex_05.hex_5c.Thm_Formalism_FourierDecayAlt_P_MAx3_R_core_term
import Theorems.hex_07.hex_35.Thm_Formalism_FourierDecayAlt_P_MAx3_R_tl_relabel
import Theorems.hex_f9.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx3_R_tl_pairwise
import Theorems.hex_af.hex_07.Thm_Formalism_FourierDecayAlt_P_MAx3_R_ss_weight
import Theorems.hex_83.hex_70.Thm_Formalism_FourierDecayAlt_P_MAx3_R_mult_real
import Theorems.hex_db.hex_44.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Ctx_twelve_le_window
import Theorems.hex_61.hex_01.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Ctx_sx_pos
import Theorems.hex_22.hex_19.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Ctx_qp_pos
import Theorems.hex_4f.hex_d1.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Ctx_mid_I
import Theorems.hex_6f.hex_44.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Ctx_xpoly_ne
import Theorems.hex_4c.hex_43.Thm_Formalism_FourierDecayAlt_P_MAx3_R_dw_true_real
import Theorems.hex_21.hex_37.Thm_Formalism_FourierDecayAlt_P_MAx3_R_dw_false_real
import Theorems.hex_d1.hex_9b.Thm_Formalism_FourierDecayAlt_P_MAx3_R_ixOf_castSucc
import Theorems.hex_78.hex_43.Thm_Formalism_FourierDecayAlt_P_MAx3_R_mult_tl
import Theorems.hex_95.hex_5b.Thm_Formalism_FourierDecayAlt_P_MAx3_R_norm_phase
import Theorems.hex_3b.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Ctx_sides
import Theorems.hex_5e.hex_1b.Thm_Formalism_FourierDecayAlt_P_MAx3_R_coef_bound
import Theorems.hex_8a.hex_8d.Thm_Formalism_FourierDecayAlt_P_nrmFacts_statement
import Theorems.hex_90.hex_79.Thm_Formalism_FourierDecayAlt_P_rho_raise


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
variable {P : M.Par} {l : ℕ} {α β Lb : ℝ} {Ntot : ℕ} {w : List ℝ} {Y s : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx3.R
namespace Ctx
theorem _root_.solution (h : Ctx P l α β Lb Ntot w Y s) (q : Qp P.r P.TT) (i i' : Iota P w.length) (m : Fin (P.k - 1))
    (hE : (ixOf P w.length i).1 = (ixOf P w.length i').1)
    (hup : M.Up P ((m : ℕ) + 1) (ixOf P w.length i').2 (ixOf P w.length i).2) :
    dwW P l (Y :: w) q (true, i) *
      ‖(((Y : ℂ) - gJ P (m, (ixOf P w.length i).2))⁻¹ - (((Y + s : ℝ) : ℂ) - gJ P (m, (ixOf P w.length i).2))⁻¹) *
        multS (wordP w) (gJ P (m, (ixOf P w.length i).2)) (ixOf P w.length i).1 *
        (phase P q * ((Real.sqrt (M.Nrm P ((m : ℕ) + 1) (ixOf P w.length i').2) : ℝ) : ℂ))‖ ^ 2 ≤
      dwW P l (Y :: w) q (false, i') *
        (4 * Real.exp 7 * Lb ^ 2 * summand P (ixOf P w.length i').2 Y ((m : ℕ) + 1)) := by
  set πt := (ixOf P w.length i).2
  set πs := (ixOf P w.length i').2
  set mm := (m : ℕ) + 1 with hmmdef
  have hmm : mm ∈ Icc 1 (P.k - 1) := by have := m.isLt; simp only [mem_Icc]; omega
  have hTT : 0 < P.TT := mul_pos h.hOK.T_pos h.hOK.T'_pos
  have hI := h.twelve_le_window
  have hYI := h.mid_I Y h.hYm
  have hLpos : 0 < Lb := by linarith [h.hL2]

  have hrho := Formalism.FourierDecayAlt.P.rho_raise P mm πs πt hup
  set ρs := M.rho P πs
  have hρt : M.rho P πt mm = ρs mm + 1 := by rw [hrho mm hmm, if_pos rfl]
  have hgJ : gJ P (m, πt) = -((ρs mm + 1 : ℝ) : ℂ) := by
    show -((M.rho P πt mm : ℝ) : ℂ) = _
    rw [hρt]

  obtain ⟨hf, hg⟩ := h.sides πs
  have hdist := hf.dist_b h.hl1 h.hlk h.hαβ Y h.hYm.1 h.hYm.2 mm hmm
  have hdist' := hg.dist_b h.hl1 h.hlk h.hαβ Y h.hYm.1 h.hYm.2 mm hmm

  have hNrm : 0 ≤ M.Nrm P mm πs := ((Formalism.FourierDecayAlt.P.nrmFacts_statement P h.hOK mm hmm πs).1 πt hup).1.le

  have hnorm : ‖(((Y : ℂ) - gJ P (m, πt))⁻¹ - (((Y + s : ℝ) : ℂ) - gJ P (m, πt))⁻¹) *
        multS (wordP w) (gJ P (m, πt)) (ixOf P w.length i).1 *
        (phase P q * ((Real.sqrt (M.Nrm P mm πs) : ℝ) : ℂ))‖ ^ 2 =
      ‖(((Y + ρs mm + 1 : ℝ) : ℂ))⁻¹ - (((Y + ρs mm + 1 + s : ℝ) : ℂ))⁻¹‖ ^ 2 *
        multR (tl w) (ρs mm) (ixOf P (w.length + 1) (true, i)).1 ^ 2 * M.Nrm P mm πs := by
    rw [mult_tl P w i true, hgJ, mult_real (ρs mm) _ (tl w) (fun a ha => (tl_real w a ha).2)]
    have hA : ((Y : ℂ) - -((ρs mm + 1 : ℝ) : ℂ))⁻¹ - (((Y + s : ℝ) : ℂ) - -((ρs mm + 1 : ℝ) : ℂ))⁻¹ =
        (((Y + ρs mm + 1 : ℝ) : ℂ))⁻¹ - (((Y + ρs mm + 1 + s : ℝ) : ℂ))⁻¹ := by
      push_cast; ring_nf
    rw [hA, norm_mul, norm_mul, norm_mul, norm_phase P hTT q, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), one_mul, mul_pow, mul_pow, Real.sq_sqrt hNrm, sq_abs]
  rw [hnorm, dw_true_real, dw_false_real]

  have hwI : ∀ p ∈ w, p ∈ Set.Icc α β := fun p hp => h.mid_I p (h.hwm p hp)
  have hxs_ne := h.xpoly_ne πs Y hYI
  have hq0 := h.qp_pos Y hYI
  have hsxs := h.sx_pos πs Y hYI
  have hsxt := h.sx_pos πt Y hYI
  have hrel : ∀ Z, sx P l πt Z * (Z + ρs mm) = sx P l πs Z * (Z + ρs mm + 1) := by
    intro Z
    have := xpoly_up P.k ρs (M.rho P πt) mm hmm hrho Z
    unfold sx
    linear_combination ((-1 : ℝ) ^ (P.k - l)) * this
  have hlenN : ((tl w).length : ℝ) ≤ Lb := by
    rw [tl_length]
    have : (w.length : ℝ) + 1 ≤ Ntot := by exact_mod_cast h.hlen
    linarith [h.hNL]
  have h6L : 6 * Lb ≤ β - α := by
    have h1 : (1 : ℝ) ≤ Ntot := by exact_mod_cast h.hNpos
    nlinarith [h.h6]
  have hsw := ss_weight (sx P l πs) (sx P l πt) (qp P) (ρs mm) Lb (β - α) Y h.hL2 (by linarith) (tl w)
    (ixOf P (w.length + 1) (true, i)).1 (ixOf P (w.length + 1) (false, i')).1
    (by
      intro b hb
      rw [tl_relabel, List.mem_map] at hb
      obtain ⟨a0, _, rfl⟩ := hb
      simp only [ixOf_castSucc, hE])
    (fun b hb => by
      obtain ⟨p, hp, e⟩ := tl_mem w hb
      rw [e, Complex.ofReal_re]
      exact ⟨(h.sx_pos πs p (hwI p hp)).1, (h.sx_pos πs p (hwI p hp)).2, h.qp_pos p (hwI p hp)⟩)
    hrel (tl_pairwise w Lb h.hord)
    (fun b hb => by obtain ⟨p, hp, e⟩ := tl_mem w hb; rw [e, Complex.ofReal_re]; exact (h.hfar p hp).1)
    hlenN (by linarith)
    (fun b hb => by
      obtain ⟨p, hp, e⟩ := tl_mem w hb
      rw [e, Complex.ofReal_re]
      have := hf.dist_b h.hl1 h.hlk h.hαβ p (h.hwm p hp).1 (h.hwm p hp).2 mm hmm
      rwa [show p - (-ρs mm - 1) = p + ρs mm + 1 by ring] at this)
    (fun b hb => by
      obtain ⟨p, hp, e⟩ := tl_mem w hb
      rw [e, Complex.ofReal_re]
      intro e0
      apply (h.xpoly_ne πs p (hwI p hp)).1
      exact Finset.prod_eq_zero hmm e0)
    hsxs.2 hsxt.1 hq0
  have hc := coef_bound (Y + ρs mm + 1) s Lb h.hsL (by
      have := hf.dist_b h.hl1 h.hlk h.hαβ Y h.hYm.1 h.hYm.2 mm hmm
      rw [show Y - (-ρs mm - 1) = Y + ρs mm + 1 by ring] at this
      linarith) hLpos
  have hct := core_term P l πs πt mm hmm hrho Y (mul_pos h.hOK.T_pos h.hOK.T'_pos).ne' hq0.ne'
    (fun e0 => hxs_ne.1 (Finset.prod_eq_zero hmm e0))
    (fun e0 => hxs_ne.2 (Finset.prod_eq_zero hmm (by rw [← e0]; ring)))
    (by intro e0; rw [qp_split] at hq0
        have : ∏ i ∈ Icc 1 P.k, (Y + (1 / 2 + P.u i)) = 0 := by
          rw [← e0]; exact Finset.prod_congr rfl fun i _ => by ring
        rw [this] at hq0; simp at hq0)
    (by intro e0; rw [qp_split] at hq0
        have : ∏ i ∈ Icc 1 P.k, (Y + (1 / 2 + P.u' i)) = 0 := by
          rw [← e0]; exact Finset.prod_congr rfl fun i _ => by ring
        rw [this] at hq0; simp at hq0)
    (by intro e0; apply hxs_ne.2; rw [← e0]; exact Finset.prod_congr rfl fun j _ => by ring)
    (by intro e0; apply hxs_ne.1; rw [← e0]; exact Finset.prod_congr rfl fun j _ => by ring)
    (hf.resA_nonneg h.hOK.k_pos mm hmm)

  set W := Wq P q ^ (w.length + 1)
  have hW : 0 ≤ W := pow_nonneg (MAx3.Wq_pos P hTT.le q).le _
  set CT := csR (sx P l πt) (qp P) (tl w) (ixOf P (w.length + 1) (true, i)).1
  set XT := xsR (sx P l πt) (tl w) (ixOf P (w.length + 1) (true, i)).1 Y
  set m2 := multR (tl w) (ρs mm) (ixOf P (w.length + 1) (true, i)).1 ^ 2
  set c2 := ‖(((Y + ρs mm + 1 : ℝ) : ℂ))⁻¹ - (((Y + ρs mm + 1 + s : ℝ) : ℂ))⁻¹‖ ^ 2
  set σ0 := csR (sx P l πs) (qp P) (tl w) (ixOf P (w.length + 1) (false, i')).1 *
    (qwR (qp P) (tl w) Y / xsR (sx P l πs) (tl w) (ixOf P (w.length + 1) (false, i')).1 (Y + 1))
  set K := Real.exp 7 * sx P l πt Y * sx P l πs (Y + 1) / qp P Y
  have hsw' : CT * XT * m2 ≤ σ0 * K := by
    calc CT * XT * m2 ≤ _ := hsw
      _ = σ0 * K := by
        show csR (sx P l πs) (qp P) (tl w) (ixOf P (w.length + 1) (false, i')).1 * (qp P Y * psR (tl w) Y) /
          (sx P l πs (Y + 1) * phR (tl w) (ixOf P (w.length + 1) (false, i')).1 (Y + 1)) * K =
          csR (sx P l πs) (qp P) (tl w) (ixOf P (w.length + 1) (false, i')).1 * (qp P Y * psR (tl w) Y /
            (sx P l πs (Y + 1) * phR (tl w) (ixOf P (w.length + 1) (false, i')).1 (Y + 1))) * K
        rw [mul_div_assoc]
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos 7).le hsxt.1.le) hsxs.2.le) hq0.le
  have hc2 : 0 ≤ c2 := sq_nonneg _
  have hσ0 : 0 ≤ σ0 := by
    have hcs := csR_pos (sx P l πs) (qp P) Lb h.hL2.le (tl w) (ixOf P (w.length + 1) (false, i')).1
      (tl_pairwise w Lb h.hord) (fun b hb => by
        obtain ⟨p, hp, e⟩ := tl_mem w hb
        rw [e, Complex.ofReal_re]
        exact ⟨(h.sx_pos πs p (hwI p hp)).1, (h.sx_pos πs p (hwI p hp)).2, h.qp_pos p (hwI p hp)⟩)
    have hps := psR_bounds Lb h.hL2.le (tl w) Y (fun b hb => by
      obtain ⟨p, hp, e⟩ := tl_mem w hb; rw [e, Complex.ofReal_re]; exact (h.hfar p hp).1)
    have hph := phR_bounds Lb h.hL2.le (tl w) (ixOf P (w.length + 1) (false, i')).1 (Y + 1) (fun b hb => by
      obtain ⟨p, hp, e⟩ := tl_mem w hb; rw [e, Complex.ofReal_re]; linarith [(h.hfar p hp).1])
    exact mul_nonneg hcs.le (div_nonneg (mul_nonneg hq0.le (by linarith [hps.1]))
      (mul_nonneg hsxs.2.le (by linarith [hph.1])))
  have hNr := hNrm
  calc W * (CT * XT) * (c2 * m2 * M.Nrm P mm πs) = W * (CT * XT * m2) * (c2 * M.Nrm P mm πs) := by ring
    _ ≤ W * (σ0 * K) * (c2 * M.Nrm P mm πs) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsw' hW) (mul_nonneg hc2 hNr)
    _ ≤ W * (σ0 * K) * (4 * Lb ^ 2 / (Y + ρs mm + 1) ^ 4 * M.Nrm P mm πs) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hNr) (mul_nonneg hW (mul_nonneg hσ0 hK))
    _ = W * σ0 * (4 * Real.exp 7 * Lb ^ 2 * (M.Nrm P mm πs * sx P l πt Y * sx P l πs (Y + 1) /
          (qp P Y * (Y + ρs mm + 1) ^ 4))) := by
        simp only [K]; field_simp
    _ ≤ W * σ0 * (4 * Real.exp 7 * Lb ^ 2 * summand P πs Y mm) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hW hσ0)
        apply mul_le_mul_of_nonneg_left hct (by positivity)
end Ctx
end Formalism.FourierDecayAlt.P.MAx3.R
