-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.tail_num
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:56:59.488332+00:00
-- url     : https://prove2.me/submissions/d6965c87-e57d-480c-b584-c88a07bd7e0a

import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Definitions.hex_4c.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdStandardLarge
import Theorems.hex_98.hex_a7.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_p1
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (a k C0 : ℝ) (N1 : ℕ) (ha : 9 ≤ a) (hk0 : 0 ≤ k) (hk : k ≤ a) (hN : 1 ≤ N1) (hC : 880 ≤ C0)
    (hL : 1 ≤ Real.log a) :
    (8 * a) ^ (4 * (N1 + 1) ^ 2) *
        (Real.exp (2 - C0 * (N1 : ℝ) ^ 2 * Real.log a / 5) * (8 * a + k) ^ ((2 * N1 + 2) ^ 2)) ≤
      Real.exp (-(C0 * (N1 : ℝ) ^ 2 * Real.log a) / 8) := by
  set L := Real.log a with hLdef
  have ha0 : 0 < a := by linarith
  have hE : Real.exp (2 * L) = a ^ 2 := by
    rw [two_mul, Real.exp_add, hLdef, Real.exp_log ha0]; ring
  have hE1 : 1 ≤ Real.exp (2 * L) := Real.one_le_exp (by linarith)
  have hb1 : 8 * a ≤ Real.exp (2 * L) := by rw [hE]; nlinarith
  have hb2 : 8 * a + k ≤ Real.exp (2 * L) := by rw [hE]; nlinarith
  have hn1 : 4 * (N1 + 1) ^ 2 ≤ 16 * N1 ^ 2 := by nlinarith
  have hn2 : (2 * N1 + 2) ^ 2 ≤ 16 * N1 ^ 2 := by nlinarith
  have p1 : (8 * a) ^ (4 * (N1 + 1) ^ 2) ≤ Real.exp (((16 * N1 ^ 2 : ℕ) : ℝ) * (2 * L)) := by
    rw [Real.exp_nat_mul]
    exact le_trans (pow_le_pow_left₀ (by linarith) hb1 _) (pow_le_pow_right₀ hE1 hn1)
  have p2 : (8 * a + k) ^ ((2 * N1 + 2) ^ 2) ≤ Real.exp (((16 * N1 ^ 2 : ℕ) : ℝ) * (2 * L)) := by
    rw [Real.exp_nat_mul]
    exact le_trans (pow_le_pow_left₀ (by linarith) hb2 _) (pow_le_pow_right₀ hE1 hn2)
  have hN1 : (1 : ℝ) ≤ (N1 : ℝ) := by exact_mod_cast hN
  have hNL : 1 ≤ (N1 : ℝ) ^ 2 * L := by nlinarith [mul_self_nonneg ((N1 : ℝ) - 1)]
  calc (8 * a) ^ (4 * (N1 + 1) ^ 2) *
        (Real.exp (2 - C0 * (N1 : ℝ) ^ 2 * L / 5) * (8 * a + k) ^ ((2 * N1 + 2) ^ 2))
      ≤ Real.exp (((16 * N1 ^ 2 : ℕ) : ℝ) * (2 * L)) *
        (Real.exp (2 - C0 * (N1 : ℝ) ^ 2 * L / 5) * Real.exp (((16 * N1 ^ 2 : ℕ) : ℝ) * (2 * L))) := by
        apply mul_le_mul p1 _ (by positivity) (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left p2 (Real.exp_pos _).le
    _ = Real.exp (((16 * N1 ^ 2 : ℕ) : ℝ) * (2 * L) + (2 - C0 * (N1 : ℝ) ^ 2 * L / 5 +
          ((16 * N1 ^ 2 : ℕ) : ℝ) * (2 * L))) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (-(C0 * (N1 : ℝ) ^ 2 * L) / 8) := by
        apply Real.exp_le_exp.mpr
        push_cast
        have : 880 * ((N1 : ℝ) ^ 2 * L) ≤ C0 * ((N1 : ℝ) ^ 2 * L) :=
          mul_le_mul_of_nonneg_right hC (by linarith)
        nlinarith
end Formalism.MainNotions.ColumnSystems.Pf
