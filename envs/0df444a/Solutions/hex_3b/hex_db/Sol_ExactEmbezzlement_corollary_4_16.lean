-- Prove2me | solution 1 for ExactEmbezzlement.corollary_4_16
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:22:34.026661+00:00
-- url     : https://prove2.me/submissions/a2176dca-aa21-4982-a84f-416c05109a28
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_7a.hex_10.Def_ExactEmbezzlement_Classification
import Theorems.hex_41.hex_a6.Thm_ExactEmbezzlement_theorem_4_15

set_option autoImplicit false

namespace C416Aux

open Polynomial

/-- `2/b` with `b` odd is never a root of an integer polynomial with constant term `-1`. -/
lemma no_root (b : ℕ) (hb : Odd b) (p : ℤ[X]) (h0 : p.eval 0 = -1) :
    Polynomial.aeval ((2 : ℝ) / b) p ≠ 0 := by
  set N := p.natDegree
  have hb0 : (b : ℝ) ≠ 0 := by
    have : b ≠ 0 := by rintro rfl; simp at hb
    exact_mod_cast this
  set S : ℤ := ∑ i ∈ Finset.range (N + 1), p.coeff i * 2 ^ i * (b : ℤ) ^ (N - i) with hSdef
  have hS : (b : ℝ) ^ N * Polynomial.aeval ((2 : ℝ) / b) p = (S : ℝ) := by
    rw [aeval_eq_sum_range, Finset.mul_sum, hSdef]
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ N := by simp at hi; omega
    have hpow : (b : ℝ) ^ N = (b : ℝ) ^ (N - i) * (b : ℝ) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi']
    rw [zsmul_eq_mul, hpow, div_pow]
    field_simp
  have hodd : Odd S := by
    rw [hSdef, Finset.sum_range_succ']
    have hc0 : p.coeff 0 = -1 := by rw [coeff_zero_eq_eval_zero, h0]
    simp only [hc0, pow_zero, mul_one, Nat.sub_zero]
    have hev : Even (∑ i ∈ Finset.range N, p.coeff (i + 1) * 2 ^ (i + 1) * (b : ℤ) ^ (N - (i + 1))) := by
      apply Finset.even_sum
      intro i _
      rw [pow_succ]
      exact ⟨p.coeff (i + 1) * 2 ^ i * (b : ℤ) ^ (N - (i + 1)), by ring⟩
    have hbN : Odd ((b : ℤ) ^ N) := (Int.odd_coe_nat b |>.mpr hb).pow
    exact hev.add_odd (by simpa using hbN.neg)
  intro h
  rw [h, mul_zero] at hS
  have hS0 : S = 0 := by exact_mod_cast hS.symm
  rw [hS0] at hodd
  obtain ⟨k, hk⟩ := hodd
  omega

end C416Aux

open C416Aux ExactEmbezzlement in
/-- Corollary 4.16 (arXiv:2605.22713v2, p. 29). -/
theorem solution :
    ({lam : ℝ | lam ∈ Set.Ioo (0 : ℝ) 1 ∧ IsAlgebraic ℚ lam ∧ ∀ d, 2 ≤ d → lam ∉ Lambda d}).Countable ∧
    ({lam : ℝ | lam ∈ Set.Ioo (0 : ℝ) 1 ∧ IsAlgebraic ℚ lam ∧ ∀ d, 2 ≤ d → lam ∉ Lambda d}).Infinite := by
  constructor
  · exact (Algebraic.countable ℚ ℝ).mono (fun x hx => hx.2.1)
  · let f : ℕ → ℝ := fun m => 2 / ((2 * m + 3 : ℕ) : ℝ)
    apply Set.infinite_of_injective_forall_mem (f := f)
    · intro m m' h
      simp only [f] at h
      have h1 : ((2 * m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((2 * m' + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp at h
      have : ((2 * m' + 3 : ℕ) : ℝ) = ((2 * m + 3 : ℕ) : ℝ) := by linarith
      have := Nat.cast_injective this
      omega
    · intro m
      have hpos : (0 : ℝ) < ((2 * m + 3 : ℕ) : ℝ) := by positivity
      have hmem : f m ∈ Set.Ioo (0 : ℝ) 1 := by
        constructor
        · exact div_pos (by norm_num) hpos
        · rw [div_lt_one hpos]; push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      refine ⟨hmem, ?_, ?_⟩
      · have : f m = algebraMap ℚ ℝ ((2 : ℚ) / ((2 * m + 3 : ℕ) : ℚ)) := by
          rw [map_div₀, map_natCast, map_ofNat]
        rw [this]
        exact isAlgebraic_algebraMap _
      · intro d hd hlam
        obtain ⟨p, hp, hp0, _, _, _⟩ := ((theorem_4_15 d hd).2.1 (f m) hmem).mp hlam
        exact no_root (2 * m + 3) (by exact ⟨m + 1, by ring⟩) p hp0 hp
