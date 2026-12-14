-- Prove2me | solution 1 for PolyEvalDS.LargeChar.theorem_1_2_steps
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:58:15.178039+00:00
-- url     : https://prove2.me/submissions/c9052d09-954f-4ed6-a75d-ab1af24e216d

import Mathlib
import Definitions.hex_af.hex_21.Def_PolyEvalDS_LargeChar_Recursions

open PolyEvalDS.LargeChar

namespace P2M_4342ce08

lemma lineSeq_closed (d : ℕ) (hd : 2 ≤ d) (k : ℕ) :
    lineSeq d k = 4 * (d : ℝ) * ((d : ℝ) ^ 59 / 4) ^ ((1 / 2 : ℝ) ^ k) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hr0 : (0 : ℝ) ≤ (d : ℝ) ^ 59 / 4 := by positivity
  induction k with
  | zero =>
    simp [lineSeq]
    ring
  | succ k ih =>
    rw [lineSeq, ih]
    have : (d : ℝ) * (4 * d * ((d : ℝ) ^ 59 / 4) ^ ((1 / 2 : ℝ) ^ k)) =
        (2 * d) ^ 2 * ((d : ℝ) ^ 59 / 4) ^ ((1 / 2 : ℝ) ^ k) := by ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hr0, pow_succ]
    ring_nf

end P2M_4342ce08

theorem solution :
    ∀ (d : ℕ) (ε : ℝ), 2 ≤ d → 0 < ε → ε ≤ 1 / 2 →
      ∃ k : ℕ,
        k ≤ ⌈Real.logb 2 (Real.log d) - Real.logb 2 (ε / 2) + Real.logb 2 60⌉₊ ∧
          lineSeq d k ≤ (4 + 4 * ε) * (d : ℝ) := by
  intro d ε hd hε hε2
  refine ⟨_, le_refl _, ?_⟩
  set K := ⌈Real.logb 2 (Real.log d) - Real.logb 2 (ε / 2) + Real.logb 2 60⌉₊ with hK
  rw [P2M_4342ce08.lineSeq_closed d hd K]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlogd : 0 < Real.log d := Real.log_pos (by linarith)
  set r0 := (d : ℝ) ^ 59 / 4 with hr0
  have hr0pos : 0 < r0 := by positivity
  suffices h : r0 ^ ((1 / 2 : ℝ) ^ K) ≤ 1 + ε by
    have h4d : 0 < 4 * (d : ℝ) := by positivity
    calc 4 * (d : ℝ) * r0 ^ ((1 / 2 : ℝ) ^ K) ≤ 4 * (d : ℝ) * (1 + ε) :=
          mul_le_mul_of_nonneg_left h h4d.le
      _ = (4 + 4 * ε) * d := by ring
  have hlogr0 : Real.log r0 ≤ 59 * Real.log d := by
    rw [hr0, Real.log_div (by positivity) (by norm_num), Real.log_pow]
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    push_cast; linarith
  have h2K : 120 * Real.log d / ε ≤ (2 : ℝ) ^ K := by
    have hx : Real.logb 2 (Real.log d) - Real.logb 2 (ε / 2) + Real.logb 2 60
        = Real.logb 2 (120 * Real.log d / ε) := by
      rw [← Real.logb_div hlogd.ne' (by positivity), ← Real.logb_mul (by positivity) (by norm_num)]
      congr 1
      field_simp
      ring
    have h1 : Real.logb 2 (120 * Real.log d / ε) ≤ K := by rw [← hx]; exact Nat.le_ceil _
    calc 120 * Real.log d / ε = (2:ℝ) ^ (Real.logb 2 (120 * Real.log d / ε)) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
      _ ≤ (2:ℝ) ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = (2:ℝ) ^ K := Real.rpow_natCast 2 K
  have hlog1 : ε / 2 ≤ Real.log (1 + ε) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : (0:ℝ) < 1 + ε)
    have h2 : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by field_simp; ring
    have h3 : ε / 2 ≤ ε / (1 + ε) := by
      apply div_le_div_of_nonneg_left hε.le (by linarith) (by linarith)
    linarith
  have hpow : (1 / 2 : ℝ) ^ K * 2 ^ K = 1 := by
    rw [← mul_pow]; norm_num
  have hhalf : 0 < (1 / 2 : ℝ) ^ K := by positivity
  have key : Real.log r0 * (1 / 2 : ℝ) ^ K ≤ Real.log (1 + ε) := by
    have e1 : Real.log r0 * (1 / 2 : ℝ) ^ K ≤ 59 * Real.log d * (1 / 2 : ℝ) ^ K :=
      mul_le_mul_of_nonneg_right hlogr0 hhalf.le
    have e2 : 59 * Real.log d ≤ ε / 2 * (2 : ℝ) ^ K := by
      have : 120 * Real.log d ≤ ε * (2:ℝ) ^ K := by
        rw [div_le_iff₀ hε] at h2K; linarith
      nlinarith
    have e3 : 59 * Real.log d * (1 / 2 : ℝ) ^ K ≤ ε / 2 * (2 : ℝ) ^ K * (1 / 2 : ℝ) ^ K :=
      mul_le_mul_of_nonneg_right e2 hhalf.le
    have e4 : ε / 2 * (2 : ℝ) ^ K * (1 / 2 : ℝ) ^ K = ε / 2 := by
      rw [mul_assoc, mul_comm ((2:ℝ) ^ K), hpow, mul_one]
    linarith
  rw [Real.rpow_def_of_pos hr0pos]
  calc Real.exp (Real.log r0 * (1 / 2 : ℝ) ^ K) ≤ Real.exp (Real.log (1 + ε)) :=
        Real.exp_le_exp.mpr key
    _ = 1 + ε := Real.exp_log (by linarith)
