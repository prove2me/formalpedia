-- Prove2me | solution 1 for PiNormality.TaylorDenominator.log_lcmUpto_le
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:16:02.19099+00:00
-- url     : https://prove2.me/submissions/221e0f73-c677-4a58-bdf1-91399222628f

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator

open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open PiNormality.TaylorDenominator
theorem solution (n : ℕ) :
    Real.log (Nat.lcmUpto n : ℝ) ≤ logConstant * n := by
  have hfour : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  by_cases hn : n < 16
  · have small : ∀ k : Fin 16, Nat.lcmUpto k ≤ 16 ^ (k : ℕ) := by decide
    have h := Real.log_le_log (show (0 : ℝ) < Nat.lcmUpto n by
      exact_mod_cast Nat.lcmUpto_pos n)
      (show (Nat.lcmUpto n : ℝ) ≤ (16 : ℝ) ^ n by exact_mod_cast small ⟨n, hn⟩)
    rw [Real.log_pow, show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at h
    dsimp [logConstant]
    push_cast at h
    linarith
  · let x : ℝ := n
    have hx : 16 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 16 ≤ n)
    have hs : 4 ≤ Real.sqrt x := by
      nlinarith [Real.sq_sqrt (show 0 ≤ x by linarith), Real.sqrt_nonneg x]
    have hhalf := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at hhalf
    have htan := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt x / 4 by linarith)
    rw [Real.log_div (by linarith) (by norm_num), Real.log_sqrt (by linarith), hfour] at htan
    have hlog : Real.log x ≤ Real.log 2 * Real.sqrt x := by
      nlinarith only [htan, mul_nonneg (show 0 ≤ Real.log 2 - 1/2 by norm_num at hhalf ⊢; linarith)
        (sub_nonneg.mpr hs)]
    rw [← Chebyshev.psi_eq_log_lcmUpto]
    change Chebyshev.psi x ≤ logConstant * x
    have h := Chebyshev.psi_le (show 1 ≤ x by linarith)
    rw [hfour] at h
    have hprod := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg x)
    have heq : Real.sqrt x * (Real.log 2 * Real.sqrt x) = Real.log 2 * x := by
      calc
        _ = Real.log 2 * (Real.sqrt x * Real.sqrt x) := by ring
        _ = _ := by rw [Real.mul_self_sqrt (show 0 ≤ x by linarith)]
    rw [heq] at hprod
    dsimp [logConstant]
    linarith
