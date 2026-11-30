-- Prove2me | solution 1 for GlobalTheory.NilpExpLog.X_pow_dvd_expPoly_comp_logPoly_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:54:15.376288+00:00
-- url     : https://prove2.me/submissions/894371f3-8a33-4ac4-ad9d-936cc657b8ae

import Mathlib
import Definitions.hex_77.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentExpLogSeries
import Theorems.hex_dc.hex_a5.Thm_GlobalTheory_NilpExpLog_X_dvd_logPoly
import Theorems.hex_27.hex_55.Thm_GlobalTheory_NilpExpLog_derivative_expPoly
import Theorems.hex_20.hex_68.Thm_GlobalTheory_NilpExpLog_one_add_X_mul_derivative_logPoly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Finset
open GlobalTheory GlobalTheory.NilpExpLog
namespace GlobalTheory.NilpExpLog
theorem _root_.solution (N : ℕ) :
    (X : ℚ[X]) ^ (N + 1) ∣ (expPoly (N + 1)).comp (logPoly (N + 1)) - (1 + X) := by
  set p := logPoly (N + 1) with hp
  set q := (expPoly (N + 1)).comp p with hqdef
  set c : ℚ[X] := C ((N.factorial : ℚ)⁻¹) with hc
  have hq' : derivative q = derivative p * (q - c * p ^ N) := by
    rw [hqdef, derivative_comp, derivative_expPoly, sub_comp, mul_comp, C_comp, X_pow_comp]
  have hX : (X : ℚ[X]) ∣ p := X_dvd_logPoly _
  have h2 := one_add_X_mul_derivative_logPoly (N + 1)
  rw [← hp] at h2
  have hQ : (X : ℚ[X]) ^ N ∣ (1 + X) * derivative (q - (1 + X)) - (q - (1 + X)) := by
    have e : (1 + X) * derivative (q - (1 + X)) - (q - (1 + X)) =
        -((-X) ^ (N + 1) * (q - c * p ^ N)) - c * p ^ N := by
      rw [derivative_sub, hq', derivative_add, derivative_one, derivative_X]
      linear_combination (q - c * p ^ N) * h2
    rw [e]
    refine dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_left ?_ _)) (dvd_mul_of_dvd_right ?_ _)
    · rw [neg_pow]; exact dvd_mul_of_dvd_right (pow_dvd_pow X (Nat.le_succ N)) _
    · exact pow_dvd_pow_of_dvd hX N
  set r := q - (1 + X) with hr
  have hr0 : r.coeff 0 = 0 := by
    obtain ⟨p0, hp0⟩ := hX
    have he : (expPoly (N + 1)).eval 0 = 1 := by
      rw [expPoly, eval_finset_sum, sum_range_succ']
      simp
    rw [coeff_zero_eq_eval_zero, hr, hqdef, eval_sub, eval_comp, hp0, eval_mul, eval_X, zero_mul, he]
    simp
  have hind : ∀ k, k ≤ N → r.coeff k = 0 := by
    intro k
    induction k with
    | zero => intro _; exact hr0
    | succ k ih =>
      intro hk
      have hk' := ih (by omega)
      have h0 := (X_pow_dvd_iff.mp hQ) k (by omega)
      rw [coeff_sub, add_mul, one_mul, coeff_add, coeff_derivative, hk', sub_zero] at h0
      have hXr : ((X : ℚ[X]) * derivative r).coeff k = 0 := by
        rcases k with _ | k
        · exact coeff_X_mul_zero _
        · rw [coeff_X_mul, coeff_derivative, hk', zero_mul]
      rw [hXr, add_zero] at h0
      have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
      exact (mul_eq_zero.mp h0).resolve_right (by exact_mod_cast hne)
  exact X_pow_dvd_iff.mpr fun d hd => hind d (by omega)
end GlobalTheory.NilpExpLog
