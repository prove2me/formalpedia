-- Prove2me | solution 1 for SpeyerVandermonde.padicVal_det_ge
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-06T02:09:28.418921+00:00
-- url     : https://prove2.me/submissions/7269d2a9-7d29-4a4b-8349-2dbfd5cf04d9

import Mathlib

namespace SpeyerVandermonde

open Finset Nat

/-- Exact floor sum: `2p · Σ_{k<N} ⌊k/p⌋ = N(N-p) + r(p-r)` with `r = N mod p`. -/
lemma floor_sum (p : ℕ) (hp : 0 < p) (N : ℕ) :
    (2 * p * (∑ k ∈ range N, k / p : ℕ) : ℤ) =
      (N : ℤ) * (N - p) + ((N % p : ℕ) : ℤ) * (p - (N % p : ℕ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    generalize ∑ k ∈ range N, k / p = S at ih ⊢
    have h1 := Nat.div_add_mod N p
    have h2 := Nat.div_add_mod (N + 1) p
    have h3 := Nat.mod_lt N hp
    have h4 := Nat.mod_lt (N + 1) hp
    have h5 : (N + 1) / p = N / p ∨ (N + 1) / p = N / p + 1 := by
      rw [Nat.succ_div]; split_ifs <;> simp
    generalize (N + 1) / p = q' at h2 h5
    generalize (N + 1) % p = r' at h2 h4 ⊢
    generalize N / p = q at h1 h5 ⊢
    generalize N % p = r at h1 h3 ih ⊢
    rcases h5 with rfl | rfl
    · have hr : r' = r + 1 := by
        have : p * q' + r' = p * q' + (r + 1) := by omega
        omega
      subst hr
      have h1' : (p : ℤ) * q' + r = N := by exact_mod_cast h1
      push_cast
      linear_combination ih + 2 * h1'
    · have h2' : p * q + p + r' = N + 1 := by rw [← h2]; ring
      have hr0 : r' = 0 := by omega
      have hr1 : r = p - 1 := by omega
      subst hr0
      have h1' : (p : ℤ) * q + r = N := by exact_mod_cast h1
      have hr1' : (r : ℤ) = p - 1 := by
        have : r + 1 = p := by omega
        have : (r : ℤ) + 1 = p := by exact_mod_cast this
        linarith
      push_cast
      rw [hr1'] at ih h1'
      linear_combination ih + 2 * h1'

lemma sf_pos (n : ℕ) : 0 < sf n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.superFactorial_succ]; exact Nat.mul_pos (Nat.factorial_pos _) ih

/-- Legendre lower bound `⌊k/p⌋ ≤ v_p(k!)`. -/
lemma div_le_padicValNat_factorial (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    k / p ≤ padicValNat p k ! := by
  rw [padicValNat_factorial (b := Nat.log p k + 2) (by omega)]
  have h : (1 : ℕ) ∈ Finset.Ico 1 (Nat.log p k + 2) := by simp
  have := Finset.single_le_sum (f := fun i => k / p ^ i) (fun i _ => Nat.zero_le _) h
  simpa using this

/-- `v_p(sf n) = Σ_{k ≤ n} v_p(k!)`. -/
lemma padicValNat_superFactorial (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    padicValNat p (sf n) = ∑ k ∈ range (n + 1), padicValNat p k ! := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.superFactorial_succ, padicValNat.mul (Nat.factorial_ne_zero _)
      (sf_pos n).ne', ih, Finset.sum_range_succ (n := n + 1)]
    ring

/-- **Vandermonde determinant as a superfactorial.** `det (j^i)_{0 ≤ i,j < n+1} = ∏_{k ≤ n} k!`. -/
theorem vandermonde_det_eq_superFactorial (n : ℕ) :
    (Matrix.of fun i j : Fin (n + 1) => ((j : ℤ) ^ (i : ℕ))).det = (sf n : ℤ) := by
  have : (Matrix.of fun i j : Fin (n + 1) => ((j : ℤ) ^ (i : ℕ))) =
      (Matrix.vandermonde fun i : Fin (n + 1) => ((i : ℕ) : ℤ)).transpose := by
    ext i j; simp [Matrix.vandermonde]
  rw [this, Matrix.det_transpose, Matrix.det_vandermonde_id_eq_superFactorial]

/-- **Speyer's Vandermonde valuation, corrected form.** For a prime `p` and every `N`, the
`p`-adic valuation of `det (j^i)_{0 ≤ i,j < N}` is at least `N(N-p)/(2p)`. -/
theorem vandermonde_padicVal_ge (p : ℕ) [hp : Fact p.Prime] (N : ℕ) :
    ((N : ℚ) * N - N * p) / (2 * p) ≤
      (padicValInt p (Matrix.of fun i j : Fin N => ((j : ℤ) ^ (i : ℕ))).det : ℚ) := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.out.pos
  rcases N with _ | n
  · simp
  rw [vandermonde_det_eq_superFactorial, padicValInt.of_nat, padicValNat_superFactorial]
  have hsum : (∑ k ∈ range (n + 1), k / p) ≤ ∑ k ∈ range (n + 1), padicValNat p k ! :=
    Finset.sum_le_sum fun k _ => div_le_padicValNat_factorial p k
  have hfs := floor_sum p hp.out.pos (n + 1)
  have hlt := Nat.mod_lt (n + 1) hp.out.pos
  generalize ∑ k ∈ range (n + 1), k / p = S at hsum hfs
  generalize ∑ k ∈ range (n + 1), padicValNat p k ! = T at hsum ⊢
  generalize (n + 1) % p = r at hfs hlt
  have hr : (0 : ℤ) ≤ (r : ℤ) * (p - r) := by
    apply mul_nonneg (by positivity)
    have : (r : ℤ) < p := by exact_mod_cast hlt
    linarith
  have keyZ : ((n + 1 : ℕ) : ℤ) * (n + 1 : ℕ) - (n + 1 : ℕ) * p ≤ 2 * p * (S : ℤ) := by
    rw [hfs]; nlinarith
  have keyQ : ((n + 1 : ℕ) : ℚ) * (n + 1 : ℕ) - (n + 1 : ℕ) * p ≤ 2 * p * (S : ℚ) := by
    exact_mod_cast keyZ
  have hsumQ : (S : ℚ) ≤ (T : ℚ) := by exact_mod_cast hsum
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Speyer's literal sentence "`p` divides the Vandermonde determinant at least `N²/(2p)` times"
fails for small `N`: for `p = 5`, `N = 10` the valuation is `5 < 10`. -/
theorem literal_bound_fails :
    (padicValInt 5 (Matrix.of fun i j : Fin 10 => ((j : ℤ) ^ (i : ℕ))).det : ℚ) <
      (10 : ℚ) * 10 / (2 * 5) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [show (10 : ℕ) = 9 + 1 from rfl, vandermonde_det_eq_superFactorial, padicValInt.of_nat]
  have h : padicValNat 5 (sf 9) = 5 := by
    rw [padicValNat_superFactorial]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [padicValNat_factorial (b := 2) (by norm_num), padicValNat_factorial (b := 2) (by norm_num),
      padicValNat_factorial (b := 2) (by norm_num), padicValNat_factorial (b := 2) (by norm_num),
      padicValNat_factorial (b := 2) (by norm_num), padicValNat_factorial (b := 2) (by norm_num),
      padicValNat_factorial (b := 2) (by norm_num), padicValNat_factorial (b := 2) (by norm_num),
      padicValNat_factorial (b := 2) (by norm_num), padicValNat_factorial (b := 2) (by norm_num)]
    decide
  rw [h]; norm_num

end SpeyerVandermonde

theorem solution (p : ℕ) [hp : Fact p.Prime] (N : ℕ) :
    ((N : ℚ) * N - N * p) / (2 * p) ≤
      (padicValInt p (Matrix.of fun i j : Fin N => ((j : ℤ) ^ (i : ℕ))).det : ℚ) :=
  SpeyerVandermonde.vandermonde_padicVal_ge p N
