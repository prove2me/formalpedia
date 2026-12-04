-- Prove2me | solution 1 for CityITPIR.lee_six
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T04:04:25.252734+00:00
-- url     : https://prove2.me/submissions/c82a7893-eda9-4368-91ec-3c169c6ef632

import Mathlib
import Definitions.hex_3c.hex_3b.Def_CityITPIR
import Theorems.hex_37.hex_04.Thm_CityITPIR_kt_query_bound
import Theorems.hex_91.hex_3c.Thm_CityITPIR_lee_answer_bound


namespace CityITPIR

open Finset Filter Real

set_option linter.unusedSectionVars false

theorem asymp_six (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1408 * (6 * logb 2 n + 1) ^ 3 < (n : ℝ) ^ (ε / 2) := by
  have ho := isLittleO_log_rpow_rpow_atTop (3 : ℝ) (half_pos hε)
  have hb := ho.bound (show (0 : ℝ) < 1 / 2000000 by norm_num)
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    (hb.and ((eventually_ge_atTop (3 : ℝ))))
  refine ⟨⌈X⌉₊ + 3, fun n hn => ?_⟩
  have hnX : X ≤ n := by
    have := Nat.le_ceil X
    have : (⌈X⌉₊ : ℝ) + 3 ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨h1, h3⟩ := hX n hnX
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans h3
  have hl2 : 0.69 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlogb : logb 2 n ≤ 1.5 * Real.log n := by
    rw [logb, div_le_iff₀ (by linarith)]
    nlinarith
  have hlb0 : 0 ≤ logb 2 n := by
    apply Real.logb_nonneg (by norm_num); linarith
  have hA : 6 * logb 2 n + 1 ≤ 10 * Real.log n := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
  have hpow : (6 * logb 2 n + 1) ^ 3 ≤ (10 * Real.log n) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hA 3
  have hpos : 0 < (n : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos hn0 _
  nlinarith

section
variable {n : ℕ} {Ω : Type} [Fintype Ω] {Q A : Fin 2 → Type}
  [∀ s, Fintype (Q s)] [∀ s, DecidableEq (Q s)] [∀ s, Fintype (A s)] [∀ s, DecidableEq (A s)]

theorem cube_bound [Nonempty Ω] (P : Scheme (Fin 2) (Fin n) Ω Q A) (hc : P.Correct)
    (hp : P.Private) :
    n ^ 3 ≤ 1408 * (2 * (max (Nat.clog 2 (Fintype.card (Q 0))) (Nat.clog 2 (Fintype.card (Q 1))) +
      max (Nat.clog 2 (Fintype.card (A 0))) (Nat.clog 2 (Fintype.card (A 1)))) + 1) ^ 3 *
      2 ^ (max (Nat.clog 2 (Fintype.card (Q 0))) (Nat.clog 2 (Fintype.card (Q 1))) +
      max (Nat.clog 2 (Fintype.card (A 0))) (Nat.clog 2 (Fintype.card (A 1)))) := by
  set q0 := Nat.clog 2 (Fintype.card (Q 0))
  set q1 := Nat.clog 2 (Fintype.card (Q 1))
  set a0 := Nat.clog 2 (Fintype.card (A 0))
  set a1 := Nat.clog 2 (Fintype.card (A 1))
  set t := max q0 q1
  set ℓ := max a0 a1
  have hKT := kt_query_bound P hc hp
  have hLee := lee_answer_bound P hc hp
  have hQ0 : Fintype.card (Q 0) ≤ 2 ^ t :=
    (Nat.le_pow_clog (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have hA0 : Fintype.card (A 0) ≤ 2 ^ ℓ :=
    (Nat.le_pow_clog (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have hA1 : Fintype.card (A 1) ≤ 2 ^ ℓ :=
    (Nat.le_pow_clog (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  have hL : a0 + a1 ≤ 2 * ℓ := by
    have := le_max_left a0 a1; have := le_max_right a0 a1; omega
  have hC : P.commBits ≤ 2 * (t + ℓ) := by
    rw [Scheme.commBits, Fin.sum_univ_two]
    have := le_max_left q0 q1; have := le_max_right q0 q1
    have := le_max_left a0 a1; have := le_max_right a0 a1
    change q0 + a0 + (q1 + a1) ≤ _
    omega
  have h2 : n ^ 2 ≤ 64 * ℓ ^ 2 * 2 ^ t := by
    refine hKT.trans ?_
    calc 16 * (a0 + a1) ^ 2 * min (Fintype.card (Q 0)) (Fintype.card (Q 1))
        ≤ 16 * (2 * ℓ) ^ 2 * 2 ^ t := by
          gcongr
          exact (min_le_left _ _).trans hQ0
      _ = 64 * ℓ ^ 2 * 2 ^ t := by ring
  have h1 : n ≤ 22 * 2 ^ ℓ * (2 * (t + ℓ) + 1) := by
    refine hLee.trans ?_
    calc 11 * (Fintype.card (A 0) + Fintype.card (A 1)) * (P.commBits + 1)
        ≤ 11 * (2 ^ ℓ + 2 ^ ℓ) * (2 * (t + ℓ) + 1) := by gcongr
      _ = 22 * 2 ^ ℓ * (2 * (t + ℓ) + 1) := by ring
  have hℓ : ℓ ≤ 2 * (t + ℓ) + 1 := by omega
  calc n ^ 3 = n ^ 2 * n := by ring
    _ ≤ (64 * ℓ ^ 2 * 2 ^ t) * (22 * 2 ^ ℓ * (2 * (t + ℓ) + 1)) := Nat.mul_le_mul h2 h1
    _ = 1408 * (ℓ ^ 2 * (2 * (t + ℓ) + 1)) * 2 ^ (t + ℓ) := by rw [pow_add]; ring
    _ ≤ 1408 * ((2 * (t + ℓ) + 1) ^ 2 * (2 * (t + ℓ) + 1)) * 2 ^ (t + ℓ) := by gcongr
    _ = 1408 * (2 * (t + ℓ) + 1) ^ 3 * 2 ^ (t + ℓ) := by ring

end

theorem lee_six' (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (Q A : Fin 2 → Type) [∀ s, Fintype (Q s)]
      [∀ s, DecidableEq (Q s)] [∀ s, Fintype (A s)] [∀ s, DecidableEq (A s)]
      (P : Scheme (Fin 2) (Fin n) Ω Q A), P.Correct → P.Private →
      (6 - ε) * logb 2 n ≤
        2 * ((max (Nat.clog 2 (Fintype.card (Q 0))) (Nat.clog 2 (Fintype.card (Q 1))) +
          max (Nat.clog 2 (Fintype.card (A 0))) (Nat.clog 2 (Fintype.card (A 1))) : ℕ) : ℝ) := by
  obtain ⟨N0, hN0⟩ := asymp_six ε hε
  refine ⟨max N0 2, fun n hn Ω _ _ Q A _ _ _ _ P hc hp => ?_⟩
  set T := max (Nat.clog 2 (Fintype.card (Q 0))) (Nat.clog 2 (Fintype.card (Q 1))) +
    max (Nat.clog 2 (Fintype.card (A 0))) (Nat.clog 2 (Fintype.card (A 1))) with hT
  have hcube := cube_bound P hc hp
  rw [← hT] at hcube
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hasy := hN0 n ((le_max_left _ _).trans hn)
  set lam := logb 2 (n : ℝ) with hlam
  have hlam0 : 0 ≤ lam := Real.logb_nonneg (by norm_num) (by linarith)
  by_contra hcon
  push Not at hcon
  have hT' : (T : ℝ) < (3 - ε / 2) * lam := by linarith
  have h2T : (2 : ℝ) ^ T < (n : ℝ) ^ (3 - ε / 2) := by
    rw [← Real.rpow_natCast]
    calc (2 : ℝ) ^ (T : ℝ) < (2 : ℝ) ^ ((3 - ε / 2) * lam) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hT'
      _ = (n : ℝ) ^ (3 - ε / 2) := by
          rw [mul_comm, Real.rpow_mul (by norm_num), hlam, Real.rpow_logb (by norm_num)
            (by norm_num) hn0]
  have hpoly : ((2 * T + 1 : ℕ) : ℝ) ^ 3 ≤ (6 * lam + 1) ^ 3 := by
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    nlinarith
  have hcubeR : (n : ℝ) ^ 3 ≤ 1408 * ((2 * T + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ T := by
    exact_mod_cast hcube
  have hsplit : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (3 - ε / 2) = (n : ℝ) ^ 3 := by
    rw [← Real.rpow_add hn0, show ε / 2 + (3 - ε / 2) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have h2pos : (0 : ℝ) < 2 ^ T := by positivity
  have hnε : (0 : ℝ) < (n : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos hn0 _
  have : (n : ℝ) ^ 3 < (n : ℝ) ^ 3 := by
    calc (n : ℝ) ^ 3 ≤ 1408 * ((2 * T + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ T := hcubeR
      _ ≤ 1408 * (6 * lam + 1) ^ 3 * (2 : ℝ) ^ T := by gcongr
      _ < (n : ℝ) ^ (ε / 2) * (2 : ℝ) ^ T := by gcongr
      _ < (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (3 - ε / 2) := by gcongr
      _ = (n : ℝ) ^ 3 := hsplit
  exact lt_irrefl _ this

end CityITPIR

open CityITPIR

theorem solution (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (Q A : Fin 2 → Type) [∀ s, Fintype (Q s)]
      [∀ s, DecidableEq (Q s)] [∀ s, Fintype (A s)] [∀ s, DecidableEq (A s)]
      (P : Scheme (Fin 2) (Fin n) Ω Q A), P.Correct → P.Private →
      (6 - ε) * Real.logb 2 n ≤
        2 * ((max (Nat.clog 2 (Fintype.card (Q 0))) (Nat.clog 2 (Fintype.card (Q 1))) +
          max (Nat.clog 2 (Fintype.card (A 0))) (Nat.clog 2 (Fintype.card (A 1))) : ℕ) : ℝ) :=
  lee_six' ε hε
