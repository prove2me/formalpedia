-- Prove2me | solution 1 for QAlgorithms.Papers.RoadmapA20.optimalQLSP_queryComplexity
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-11T20:19:27.680448+00:00
-- url     : https://prove2.me/submissions/db55bf5c-86fd-4f18-addb-5fb3a3b8f7a5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_35.hex_08.Def_QAlgorithms_Defs_OptimalQLSPComplexity
import Theorems.hex_07.hex_4f.Thm_QAlgorithms_OptimalQLSPPaper_theorem_10
import Theorems.hex_9c.hex_67.Thm_QAlgorithms_OptimalQLSPPaper_hermitian_reduction
import Theorems.hex_f4.hex_dc.Thm_QAlgorithms_OptimalQLSPPaper_theorem_4_hermitian

set_option autoImplicit false

open QAlgorithms

theorem solution :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∃ kappa0 : ℝ, 1 ≤ kappa0 ∧
      ∃ d0 : ℕ, 1 ≤ d0 ∧
      ∃ eps0 : ℝ, 0 < eps0 ∧ eps0 < 1 ∧
      ∀ kappa : ℝ, ∀ hkappa : 1 ≤ kappa, kappa0 ≤ kappa →
      ∀ d : ℕ, ∀ hd : 1 ≤ d, d0 ≤ d →
      ∀ eps : ℝ, ∀ heps : 0 < eps ∧ eps < 1, eps ≤ eps0 →
        ENNReal.ofReal (c * kappa * Real.sqrt (d : ℝ) * Real.log (1 / eps)) ≤
          OptimalQLSP.queryComplexity d hd kappa eps hkappa heps ∧
        OptimalQLSP.queryComplexity d hd kappa eps hkappa heps ≤
          ENNReal.ofReal (C * kappa * Real.sqrt (d : ℝ) * Real.log (1 / eps)) := by
  obtain ⟨c, hc_pos, kappa0, hkappa0, d0, hd0, eps0, heps0_pos, heps0_lt, h10⟩ :=
    QAlgorithms.OptimalQLSPPaper.theorem_10
  obtain ⟨C_hr, hChr_pos, h_hr⟩ := QAlgorithms.OptimalQLSPPaper.hermitian_reduction
  obtain ⟨C_h, hCh_pos, h_h⟩ := QAlgorithms.OptimalQLSPPaper.theorem_4_hermitian
  refine ⟨c, 2 * C_hr * C_h, hc_pos, by positivity, kappa0, hkappa0, d0, hd0,
    min eps0 (1 / 2), lt_min heps0_pos (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
  intro kappa hkappa hkappa_ge d hd hd_ge eps heps heps_le
  refine ⟨h10 kappa hkappa hkappa_ge d hd hd_ge eps heps (le_trans heps_le (min_le_left _ _)), ?_⟩
  have h_red := h_hr d hd kappa eps hkappa heps
  have h_herm := h_h d kappa eps hd hkappa heps.1 heps.2
  have h_mul : OptimalQLSP.queryComplexity d hd kappa eps hkappa heps ≤
      ENNReal.ofReal C_hr * ENNReal.ofReal (C_h * kappa * Real.sqrt (d : ℝ) * Real.log (2 / eps)) :=
    le_trans h_red (by gcongr)
  have h_eps_half : eps ≤ 1 / 2 := le_trans heps_le (min_le_right _ _)
  have h_two_le : (2 : ℝ) ≤ 1 / eps := (le_div_iff₀ heps.1).mpr (by linarith)
  have h_log_two : Real.log 2 ≤ Real.log (1 / eps) := Real.log_le_log (by norm_num) h_two_le
  have h_log_eq : Real.log (2 / eps) = Real.log 2 + Real.log (1 / eps) := by
    rw [div_eq_mul_inv, Real.log_mul (by norm_num) (inv_ne_zero (ne_of_gt heps.1)), one_div]
  have h_log_le : Real.log (2 / eps) ≤ 2 * Real.log (1 / eps) := by linarith
  have h_coeff_nonneg : 0 ≤ C_h * kappa * Real.sqrt (d : ℝ) := by positivity
  have h_real_le :
      C_hr * (C_h * kappa * Real.sqrt (d : ℝ) * Real.log (2 / eps)) ≤
        2 * C_hr * C_h * kappa * Real.sqrt (d : ℝ) * Real.log (1 / eps) := by
    calc
      C_hr * (C_h * kappa * Real.sqrt (d : ℝ) * Real.log (2 / eps))
          ≤ C_hr * (C_h * kappa * Real.sqrt (d : ℝ) * (2 * Real.log (1 / eps))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h_log_le h_coeff_nonneg) (le_of_lt hChr_pos)
      _ = 2 * C_hr * C_h * kappa * Real.sqrt (d : ℝ) * Real.log (1 / eps) := by ring
  rw [← ENNReal.ofReal_mul (le_of_lt hChr_pos)] at h_mul
  exact le_trans h_mul (ENNReal.ofReal_le_ofReal h_real_le)
