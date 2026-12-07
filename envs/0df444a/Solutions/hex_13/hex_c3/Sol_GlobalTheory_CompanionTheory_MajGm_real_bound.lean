-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MajGm.real_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:33:52.114631+00:00
-- url     : https://prove2.me/submissions/f712ed43-40d0-40c8-8df1-005b272b29ce

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_8f.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantLePowNeg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajGm
namespace GlobalTheory.CompanionTheory.MajGm
theorem _root_.solution (ε r : ℝ) (m : ℕ) (hε : 0 < ε) (hm : 2 * ε ≤ m) (hr : 0 < r) :
    r ^ (-4 + ε) * ((1 + r) ^ m)⁻¹ * r ^ 2 ≤ (r ^ 2)⁻¹ * min ((r / 1) ^ ε) ((1 / r) ^ ε) := by
  have e1 : r ^ (-4 + ε) * r ^ 2 = (r ^ 2)⁻¹ * r ^ ε := by
    rw [Real.rpow_add hr, show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le,
      Real.rpow_natCast]
    field_simp
  have hw0 : 0 < ((1 + r) ^ m)⁻¹ := by positivity
  have hw1 : ((1 + r) ^ m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hrε : 0 < r ^ ε := Real.rpow_pos_of_pos hr _
  have key : r ^ ε * ((1 + r) ^ m)⁻¹ ≤ min ((r / 1) ^ ε) ((1 / r) ^ ε) := by
    refine le_min ?_ ?_
    · rw [div_one]
      exact mul_le_of_le_one_right hrε.le hw1
    · rcases le_total r 1 with h | h
      · have : r ≤ 1 / r := by
          rw [le_div_iff₀ hr]
          nlinarith
        calc r ^ ε * ((1 + r) ^ m)⁻¹ ≤ r ^ ε := mul_le_of_le_one_right hrε.le hw1
          _ ≤ (1 / r) ^ ε := Real.rpow_le_rpow hr.le this hε.le
      · have h2 : r ^ (2 * ε) ≤ (1 + r) ^ m := by
          calc r ^ (2 * ε) ≤ r ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le h hm
            _ = r ^ m := Real.rpow_natCast _ _
            _ ≤ (1 + r) ^ m := pow_le_pow_left₀ hr.le (by linarith) _
        have h3 : (1 / r) ^ ε = (r ^ ε)⁻¹ := by
          rw [one_div, Real.inv_rpow hr.le]
        have h4 : r ^ (2 * ε) = r ^ ε * r ^ ε := by
          rw [two_mul, Real.rpow_add hr]
        rw [h4] at h2
        rw [h3, ← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
          le_div_iff₀ hrε]
        exact h2
  calc r ^ (-4 + ε) * ((1 + r) ^ m)⁻¹ * r ^ 2
      = (r ^ (-4 + ε) * r ^ 2) * ((1 + r) ^ m)⁻¹ := by ring
    _ = (r ^ 2)⁻¹ * (r ^ ε * ((1 + r) ^ m)⁻¹) := by rw [e1]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)
end GlobalTheory.CompanionTheory.MajGm
