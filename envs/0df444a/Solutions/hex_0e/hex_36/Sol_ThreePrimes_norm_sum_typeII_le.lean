-- Prove2me | solution 1 for ThreePrimes.norm_sum_typeII_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:31:57.225656+00:00
-- url     : https://prove2.me/submissions/1925928e-1fda-496e-a7e9-44f29456d279

import Mathlib
import Definitions.hex_04.hex_2f.Def_TP_ThreePrimes_Vinogradov
import Theorems.hex_07.hex_a2.Thm_ThreePrimes_sum_conv_mul_weight
import Theorems.hex_5d.hex_22.Thm_ThreePrimes_typeII_sq_le
import Theorems.hex_84.hex_ea.Thm_ThreePrimes_typeII_block_real

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ElliottHalberstam

theorem high_vonMangoldt_mul_zeta_nonneg (V k : ℕ) :
    0 ≤ (high Λ V * (ζ : ArithmeticFunction ℝ)) k := by
  rw [coe_mul_zeta_apply]
  refine sum_nonneg fun e _ ↦ ?_
  rw [high_apply]
  split_ifs
  · exact le_rfl
  · exact vonMangoldt_nonneg

theorem high_vonMangoldt_mul_zeta_le (V k : ℕ) :
    (high Λ V * (ζ : ArithmeticFunction ℝ)) k ≤ Real.log k := by
  rw [coe_mul_zeta_apply, ← vonMangoldt_sum]
  refine sum_le_sum fun e _ ↦ ?_
  rw [high_apply]
  split_ifs
  · exact vonMangoldt_nonneg
  · exact le_rfl

theorem high_vonMangoldt_mul_zeta_eq_zero {V k : ℕ} (hk : k ≤ V) :
    (high Λ V * (ζ : ArithmeticFunction ℝ)) k = 0 := by
  rw [coe_mul_zeta_apply]
  refine sum_eq_zero fun e he ↦ ?_
  have : e ≤ V := (Nat.divisor_le he).trans hk
  simp [this]

end ElliottHalberstam
end

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ElliottHalberstam

/-- Dyadic blocks `(2^j U, 2^(j+1) U]`, `j < J`, tile `(U, 2^J U]`. -/
theorem sum_dyadic {R : Type*} [AddCommMonoid R] (f : ℕ → R) (U J : ℕ) :
    ∑ j ∈ range J, ∑ d ∈ Ioc (2 ^ j * U) (2 * (2 ^ j * U)), f d =
      ∑ d ∈ Ioc U (2 ^ J * U), f d := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ih, show 2 ^ (J + 1) * U = 2 * (2 ^ J * U) by ring]
    exact sum_Ioc_consecutive f (Nat.le_mul_of_pos_left U (by positivity)) (by omega)

end ElliottHalberstam
end

section
open Finset Complex ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ThreePrimes

theorem norm_moebius_le_one (m : ℕ) : ‖((μ : ArithmeticFunction ℝ) m : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, intCoe_apply]
  exact_mod_cast abs_moebius_le_one

end ThreePrimes
end

open Finset Complex ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ThreePrimes
theorem solution {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {N U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) :
    ‖∑ n ∈ Ioc 0 N, ((high (μ : ArithmeticFunction ℝ) U * high Λ V *
        (ζ : ArithmeticFunction ℝ)) n : ℂ) * e (n * α)‖ ≤
      (Nat.log 2 N + 1) * (Real.log N * √(N * WII q N U V)) := by
  set b := high Λ V * (ζ : ArithmeticFunction ℝ) with hb
  set F : ℕ → ℂ := fun m ↦ ((high (μ : ArithmeticFunction ℝ) U m : ℝ) : ℂ) *
    ∑ k ∈ Ioc 0 (N / m), ((b k : ℝ) : ℂ) * e (((m * k : ℕ) : ℝ) * α) with hF
  set J := Nat.log 2 N + 1 with hJ
  have hNJ : N < 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num) N
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  rw [mul_assoc, sum_conv_mul_weight]
  -- restrict to `U < m ≤ 2^J U`
  have hF0 : ∀ m, m ≤ U → F m = 0 := by
    intro m hm
    simp only [hF, high_apply, if_pos hm, Complex.ofReal_zero, zero_mul]
  have hF1 : ∀ m, N < m → F m = 0 := by
    intro m hm
    simp only [hF, Nat.div_eq_of_lt hm, Ioc_self, sum_empty, mul_zero]
  have hrestrict : ∑ m ∈ Ioc 0 N, F m = ∑ m ∈ Ioc U (2 ^ J * U), F m := by
    have h2JU : N ≤ 2 ^ J * U := hNJ.le.trans (Nat.le_mul_of_pos_right _ hU)
    rw [sum_subset (Ioc_subset_Ioc_right (a := 0) h2JU) (fun m hm hm' ↦ by
      simp only [mem_Ioc, not_and, not_le] at hm hm'
      exact hF1 m (hm' hm.1))]
    rw [← sum_Ioc_consecutive F (Nat.zero_le U) (Nat.le_mul_of_pos_left U (by positivity))]
    rw [sum_eq_zero (fun m hm ↦ hF0 m (mem_Ioc.1 hm).2), zero_add]
  rw [show (∑ m ∈ Ioc 0 N, ((high (μ : ArithmeticFunction ℝ) U m : ℝ) : ℂ) *
      ∑ k ∈ Ioc 0 (N / m), ((b k : ℝ) : ℂ) * e (((m * k : ℕ) : ℝ) * α)) = ∑ m ∈ Ioc 0 N, F m
      from rfl, hrestrict, ← sum_dyadic F U J]
  refine (norm_sum_le _ _).trans ?_
  have hblock : ∀ j ∈ range J, ‖∑ m ∈ Ioc (2 ^ j * U) (2 * (2 ^ j * U)), F m‖ ≤
      Real.log N * √(N * WII q N U V) := by
    intro j _
    set M₁ := 2 ^ j * U with hM₁
    have hM1 : 1 ≤ M₁ := Nat.one_le_iff_ne_zero.2 (by positivity)
    set b' : ℕ → ℂ := fun k ↦ if k ≤ N then ((b k : ℝ) : ℂ) else 0 with hb'
    have hinner : ∀ m ∈ Ioc M₁ (2 * M₁), F m = ((high (μ : ArithmeticFunction ℝ) U m : ℝ) : ℂ) *
        ∑ k ∈ Ioc 0 (N / m), b' k * e (((m * k : ℕ) : ℝ) * α) := by
      intro m hm
      simp only [hF]
      congr 1
      refine sum_congr rfl fun k hk ↦ ?_
      simp only [mem_Ioc] at hk
      have : k ≤ N := hk.2.trans (Nat.div_le_self N m)
      simp only [hb', if_pos this]
    rw [sum_congr rfl hinner]
    by_cases hKV : N / M₁ ≤ V
    · -- the block vanishes
      have : ∀ m ∈ Ioc M₁ (2 * M₁), ((high (μ : ArithmeticFunction ℝ) U m : ℝ) : ℂ) *
          ∑ k ∈ Ioc 0 (N / m), b' k * e (((m * k : ℕ) : ℝ) * α) = 0 := by
        intro m hm
        simp only [mem_Ioc] at hm
        rw [sum_eq_zero, mul_zero]
        intro k hk
        simp only [mem_Ioc] at hk
        have hkV : k ≤ V := hk.2.trans ((Nat.div_le_div_left hm.1.le (by omega)).trans hKV)
        simp only [hb', hb, high_vonMangoldt_mul_zeta_eq_zero hkV]
        simp
      rw [sum_eq_zero this, norm_zero]
      positivity
    · push Not at hKV
      have hMV : (V + 1) * M₁ ≤ N := (Nat.le_div_iff_mul_le (by omega)).1 hKV
      have hb'le : ∀ k, ‖b' k‖ ≤ Real.log N := by
        intro k
        simp only [hb']
        split_ifs with hk
        · rw [Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (high_vonMangoldt_mul_zeta_nonneg V k)]
          refine (high_vonMangoldt_mul_zeta_le V k).trans ?_
          rcases Nat.eq_zero_or_pos k with rfl | hk0
          · simp only [Nat.cast_zero, Real.log_zero]; exact hlogN
          · exact Real.log_le_log (by exact_mod_cast hk0) (by exact_mod_cast hk)
        · simp [hlogN]
      have hsq := typeII_sq_le hq hcop hα N M₁ (2 * M₁) hM1
        (fun m ↦ ((high (μ : ArithmeticFunction ℝ) U m : ℝ) : ℂ)) b'
        (A := 1) (B := Real.log N) (fun m ↦ by
          simp only [high_apply]
          split_ifs
          · simp
          · exact norm_moebius_le_one m) hb'le
      have h2M : (2 * M₁ - M₁ : ℕ) = M₁ := by omega
      rw [h2M] at hsq
      set K := N / M₁ with hK
      have hM0 : (0 : ℝ) < M₁ := by exact_mod_cast hM1
      have hMk : (M₁ : ℝ) * K ≤ N := by
        have := Nat.div_mul_le_self N M₁
        rw [mul_comm]
        exact_mod_cast this
      have hMU : (U : ℝ) ≤ M₁ := by
        have : U ≤ M₁ := Nat.le_mul_of_pos_left U (by positivity)
        exact_mod_cast this
      have hMV' : (M₁ : ℝ) * V ≤ N := by
        have : M₁ * V ≤ N := by nlinarith
        exact_mod_cast this
      have hreal := typeII_block_real hq hU hV hM0 (by positivity) hMk hMU hMV'
      have hl : 0 ≤ Real.log (2 * q) := Real.log_nonneg (by
        have : (2 : ℝ) ≤ q := by exact_mod_cast hq
        linarith)
      have hW : 0 ≤ (N : ℝ) * WII q N U V := le_trans (by positivity) hreal
      have hbound : ‖∑ m ∈ Ioc M₁ (2 * M₁), ((high (μ : ArithmeticFunction ℝ) U m : ℝ) : ℂ) *
          ∑ k ∈ Ioc 0 (N / m), b' k * e (((m * k : ℕ) : ℝ) * α)‖ ^ 2 ≤
            (Real.log N * √(N * WII q N U V)) ^ 2 := by
        refine hsq.trans ?_
        rw [mul_pow, Real.sq_sqrt hW]
        calc (M₁ : ℝ) * 1 ^ 2 * (Real.log N ^ 2 * K * ((4 * K / q + 1) *
              (2 * M₁ + 4 * q * (1 + Real.log (2 * q)))))
            = Real.log N ^ 2 * ((M₁ : ℝ) * K * ((4 * K / q + 1) *
              (2 * M₁ + 4 * q * (1 + Real.log (2 * q))))) := by ring
          _ ≤ Real.log N ^ 2 * (N * WII q N U V) :=
              mul_le_mul_of_nonneg_left hreal (by positivity)
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hbound
  calc ∑ j ∈ range J, ‖∑ m ∈ Ioc (2 ^ j * U) (2 * (2 ^ j * U)), F m‖
      ≤ ∑ _j ∈ range J, Real.log N * √(N * WII q N U V) := sum_le_sum hblock
    _ = (Nat.log 2 N + 1) * (Real.log N * √(N * WII q N U V)) := by
        rw [sum_const, card_range, nsmul_eq_mul, hJ]
        push_cast
        ring
