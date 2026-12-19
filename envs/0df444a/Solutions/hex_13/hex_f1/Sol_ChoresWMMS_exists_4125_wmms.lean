-- Prove2me | solution 1 for ChoresWMMS.exists_4125_wmms
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:51:46.873827+00:00
-- url     : https://prove2.me/submissions/f44a7e83-c02c-49c2-8935-40de67a44426

import Theorems.hex_c3.hex_d3.Thm_ChoresWMMS_exists_alpha_wmms

open ChoresWMMS

namespace E4125

lemma log_11_10 : (0.0953 : ℝ) ≤ Real.log (11 / 10) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1 / 11 : ℝ)) (by norm_num [abs_of_pos]) 4
  have h1 : Real.log (1 - 1 / 11) = - Real.log (11 / 10) := by
    rw [show (1 : ℝ) - 1 / 11 = (11 / 10)⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := (abs_le.mp h).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  linarith

lemma log_30_11 : Real.log (30 / 11) < (1.0034 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 : (1 : ℝ) + 0.0034 ≤ Real.exp 0.0034 := by
    have := Real.add_one_le_exp (0.0034 : ℝ); linarith
  have h3 : Real.exp (1.0034 : ℝ) = Real.exp 1 * Real.exp 0.0034 := by
    rw [← Real.exp_add]; norm_num
  rw [h3]
  have : (2.7182818283 : ℝ) * 1.0034 ≤ Real.exp 1 * Real.exp 0.0034 :=
    mul_le_mul h1.le (by linarith) (by norm_num) (Real.exp_pos 1).le
  linarith

end E4125

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : ChoresWMMS.Instance N M) (hI : I.Valid) :
    ∃ A : M → N, IsApproxWMMS I 4.125 A := by
  obtain ⟨A, hA⟩ := exists_alpha_wmms (11 / 10) 3 (by norm_num) (by norm_num) I hI
  refine ⟨A, fun i => ?_⟩
  have hL1 := E4125.log_11_10
  have hL2 : Real.log (3 / (11 / 10)) < 1.0034 := by
    rw [show (3 : ℝ) / (11 / 10) = 30 / 11 by norm_num]; exact E4125.log_30_11
  have hα : (11 / 10 : ℝ) + (1 + Real.log (3 / (11 / 10))) /
      ((1 + Real.log (11 / 10)) / (11 / 10) - 1 / 3) ≤ 4.125 := by
    have hden : (0.66 : ℝ) < (1 + Real.log (11 / 10)) / (11 / 10) - 1 / 3 := by
      have : (1 + Real.log (11 / 10)) / (11 / 10) = (1 + Real.log (11 / 10)) * (10 / 11) := by
        field_simp
      rw [this]; nlinarith
    have hden0 : 0 < (1 + Real.log (11 / 10)) / (11 / 10) - 1 / 3 := by linarith
    rw [← le_sub_iff_add_le', div_le_iff₀ hden0]
    have : (1 + Real.log (11 / 10)) / (11 / 10) = (1 + Real.log (11 / 10)) * (10 / 11) := by
      field_simp
    rw [this]
    nlinarith
  have hW : 0 ≤ WMMS I i := by
    obtain ⟨B, -, hB⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := M → N))
      (fun A => unfairness I i A)
    unfold WMMS; rw [hB]
    apply mul_nonneg (hI.1 i).le
    obtain ⟨j⟩ := ‹Nonempty N›
    exact le_trans (div_nonneg (Finset.sum_nonneg (fun e _ => hI.2 i e)) (hI.1 j).le)
      (Finset.le_sup' (fun j => I.cost i (bundle B j) / I.w j) (Finset.mem_univ j))
  exact (hA i).trans (mul_le_mul_of_nonneg_right hα hW)
