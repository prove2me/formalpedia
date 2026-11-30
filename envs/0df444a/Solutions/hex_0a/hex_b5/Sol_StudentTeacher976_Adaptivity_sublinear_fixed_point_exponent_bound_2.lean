-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.sublinear_fixed_point_exponent_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T07:06:17.171423+00:00
-- url     : https://prove2.me/submissions/322634a2-454c-4616-86e7-829bebfe40d0

import Theorems.hex_f7.hex_c2.Thm_StudentTeacher976_Adaptivity_positive_sublinear_scale_inverse_bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

section
open StudentTeacher976.Adaptivity
theorem solution (g : ℕ→ℕ) (ε : ℝ) (hε : 0<ε)
    (hbound : ∀s : ℕ,0<s → (g s : ℝ)≤(s : ℝ)^(1-ε))
    (n k : ℕ) (hn : 0<n) (hk : 0<k) (hfix : k=g (n*k)) :
    (k : ℝ)≤(n : ℝ)^((1-ε)/ε) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hmR : 0 < (n * k : ℕ) := Nat.mul_pos hn hk
  have hmReal : 0 < ((n * k : ℕ) : ℝ) := by exact_mod_cast hmR
  have hcap := hbound (n*k) hmR
  rw [←hfix] at hcap
  have hscale : ((n*k : ℕ) : ℝ) ≤ (n : ℝ) * ((n*k : ℕ) : ℝ) ^ (1-ε) := by
    simpa only [Nat.cast_mul] using mul_le_mul_of_nonneg_left hcap hnR.le
  have hinv := positive_sublinear_scale_inverse_bound ε hε ((n*k : ℕ) : ℝ) (n : ℝ) hmReal hscale
  have hdiv := div_le_div_of_nonneg_right hinv hnR.le
  have hkEq : (k : ℝ) = ((n*k : ℕ) : ℝ)/(n : ℝ) := by
    rw [Nat.cast_mul]
    field_simp [ne_of_gt hnR]
  have he : (1/ε)-(1 : ℝ) = (1-ε)/ε := by
    field_simp [ne_of_gt hε]
    <;> ring
  have hpow : (n : ℝ)^(1/ε)/(n : ℝ) = (n : ℝ)^((1-ε)/ε) := by
    simpa only [Real.rpow_one, he] using (Real.rpow_sub hnR (1/ε) 1).symm
  exact hkEq.trans_le (hdiv.trans_eq hpow)
end
