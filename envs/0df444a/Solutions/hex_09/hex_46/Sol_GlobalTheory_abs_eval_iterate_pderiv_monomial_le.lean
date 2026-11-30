-- Prove2me | solution 1 for GlobalTheory.abs_eval_iterate_pderiv_monomial_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:34:42.432225+00:00
-- url     : https://prove2.me/submissions/a55fcca1-48f7-450f-90a1-59ba91526596

import Mathlib
import Definitions.hex_93.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeHomogeneousBound
import Theorems.hex_57.hex_a0.Thm_GlobalTheory_iterate_pderiv_monomial_descFactorial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {N k n : ℕ} (m : Fin N →₀ ℕ) (c : ℝ) (i : Fin N)
    (U : ℝ) (v : Fin N → ℝ) (hm : ∑ a, m a = k) (hU : 0 ≤ U) (hv : ∀ a, |v a| ≤ U) :
    |eval v ((pderiv i)^[n] (monomial m c))| ≤ |c| * (k : ℝ) ^ n * U ^ (k - n) := by
  rw [iterate_pderiv_monomial_descFactorial]
  by_cases h : m i < n
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 h]
    simp only [Nat.cast_zero, mul_zero, map_zero, abs_zero, monomial_zero]
    positivity
  · push_neg at h
    have hik : m i ≤ k := hm ▸ Finset.single_le_sum (f := fun a => m a)
      (fun a _ => Nat.zero_le _) (Finset.mem_univ i)
    have hsum : ∑ a, (m - Finsupp.single i n : Fin N →₀ ℕ) a = k - n := by
      have h1 : ∑ a, ((m - Finsupp.single i n : Fin N →₀ ℕ) a + Finsupp.single i n a) = k := by
        rw [← hm]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Finsupp.coe_tsub, Pi.sub_apply]
        by_cases ha : a = i
        · subst ha; simp only [Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne ha]; omega
      rw [Finset.sum_add_distrib] at h1
      have h2 : ∑ a, (Finsupp.single i n : Fin N →₀ ℕ) a = n := by
        simp [Finsupp.single_apply]
      omega
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun a => pow_zero _), abs_mul, abs_mul,
      Finset.abs_prod, ← hsum, ← Finset.prod_pow_eq_pow_sum]
    have h3 : |(((m i).descFactorial n : ℕ) : ℝ)| ≤ (k : ℝ) ^ n := by
      rw [Nat.abs_cast]
      exact_mod_cast (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hik n)
    refine mul_le_mul (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)) ?_ ?_ (by positivity)
    · refine Finset.prod_le_prod (fun a _ => abs_nonneg _) fun a _ => ?_
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hv a) _
    · exact Finset.prod_nonneg fun a _ => abs_nonneg _
end GlobalTheory
