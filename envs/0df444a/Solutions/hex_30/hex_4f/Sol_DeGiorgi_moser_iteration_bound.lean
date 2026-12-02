-- Prove2me | solution 1 for DeGiorgi.moser_iteration_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:00:49.496881+00:00
-- url     : https://prove2.me/submissions/9a570c81-e945-49bd-be20-c06e604bfe07

import Definitions.hex_52.hex_de.Def_DeGiorgi_MoserIteration_CutoffPrep_PreEstimate
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_ff.hex_8c.Def_DeGiorgi_MoserIteration_Iteration
import Theorems.hex_86.hex_92.Thm_DeGiorgi_moser_step_majorant_le
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_7b.hex_82.Thm_DeGiorgi_moserExponentSeq_succ
import Theorems.hex_84.hex_2a.Thm_DeGiorgi_moserExponentSeq_zero
import Theorems.hex_71.hex_e0.Thm_DeGiorgi_moserRadius_le_one
import Theorems.hex_88.hex_d7.Thm_DeGiorgi_moserRadius_pos
import Theorems.hex_ce.hex_b1.Thm_DeGiorgi_moserRadius_succ_lt
import Theorems.hex_39.hex_08.Thm_DeGiorgi_moserRadius_zero
import Theorems.hex_db.hex_2a.Thm_DeGiorgi_moser_preMoser
import Theorems.hex_33.hex_1f.Thm_DeGiorgi_one_le_C_MoserAnchor
import Theorems.hex_c2.hex_16.Thm_DeGiorgi_one_lt_moserExponentSeq
import Theorems.hex_f0.hex_72.Thm_P2M_DeGiorgi_EllipticCoeff___nonneg_8b14a882e426
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀)
    (hsub : IsSubsolution A.1 u)
    (hposInt :
      IntegrableOn (fun x => |max (u x) 0| ^ p₀)
        (Metric.ball (0 : E) 1) volume) :
    ∀ n,
      IntegrableOn (fun x => |max (u x) 0| ^ moserExponentSeq d p₀ n)
        (Metric.ball (0 : E) (moserRadius n)) volume ∧
      moserIterNorm (d := d) (u := u) p₀ n ≤
        moserIterMajorant (d := d) A (u := u) p₀ n := by
  intro n
  induction n with
  | zero =>
      constructor
      · simpa [moserExponentSeq_zero, moserRadius_zero] using hposInt
      · simp [moserIterNorm, moserIterIntegral, moserIterMajorant, moserExponentSeq_zero,
          moserRadius_zero]
  | succ n ihn =>
      rcases ihn with ⟨hInt_n, hbound_n⟩
      let p_n : ℝ := moserExponentSeq d p₀ n
      have hp_n : 1 < p_n := by
        simpa [p_n] using one_lt_moserExponentSeq (d := d) hd hp₀ n
      have hpre :=
        moser_preMoser (d := d) hd A (u := u) (p := p_n)
          (r := moserRadius (n + 1)) (s := moserRadius n)
          hp_n (moserRadius_pos (n + 1)) (moserRadius_succ_lt n)
          (moserRadius_le_one n) hsub (by simpa [p_n] using hInt_n)
      rcases hpre with ⟨hInt_succ, hbound_succ⟩
      refine ⟨?_, ?_⟩
      · simpa [p_n, moserExponentSeq_succ, moserIterIntegral, mul_comm, mul_left_comm,
          mul_assoc] using hInt_succ
      · have hfactor_nonneg :
            0 ≤
              ((C_MoserAnchor d / (moserRadius n - moserRadius (n + 1)) ^ 2) *
                  (A.1.Λ * (p_n / (p_n - 1)) ^ 2 + 1)) ^ (1 / p_n) := by
            have harg_nonneg :
                0 ≤
                  (C_MoserAnchor d / (moserRadius n - moserRadius (n + 1)) ^ 2) *
                    (A.1.Λ * (p_n / (p_n - 1)) ^ 2 + 1) := by
              have hanchor_nonneg : 0 ≤ C_MoserAnchor d := by
                exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (one_le_C_MoserAnchor (d := d))
              refine mul_nonneg ?_ ?_
              · exact div_nonneg hanchor_nonneg (sq_nonneg _)
              · nlinarith [A.1.Λ_nonneg, sq_nonneg (p_n / (p_n - 1))]
            exact Real.rpow_nonneg harg_nonneg _
        calc
          moserIterNorm (d := d) (u := u) p₀ (n + 1)
              ≤ ((C_MoserAnchor d / (moserRadius n - moserRadius (n + 1)) ^ 2) *
                    (A.1.Λ * (p_n / (p_n - 1)) ^ 2 + 1)) ^ (1 / p_n) *
                  moserIterNorm (d := d) (u := u) p₀ n := by
                    simpa [moserIterNorm, moserIterIntegral, p_n, moserExponentSeq_succ,
                      mul_comm, mul_left_comm, mul_assoc] using hbound_succ
          _ ≤ ((C_MoserAnchor d / (moserRadius n - moserRadius (n + 1)) ^ 2) *
                    (A.1.Λ * (p_n / (p_n - 1)) ^ 2 + 1)) ^ (1 / p_n) *
                  moserIterMajorant (d := d) A (u := u) p₀ n := by
                    exact mul_le_mul_of_nonneg_left hbound_n hfactor_nonneg
          _ ≤ moserIterMajorant (d := d) A (u := u) p₀ (n + 1) := by
                    simpa [p_n] using
                      moser_step_majorant_le (d := d) hd A (u := u) hp₀ n
end DeGiorgi
