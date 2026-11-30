-- Prove2me | solution 1 for FoundationsML.MultiClass.dyadic_margin_levels_union_tail_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:29:56.337498+00:00
-- url     : https://prove2.me/submissions/520289ab-7aa1-498b-9fd7-c9102c542410

import Mathlib

open Real

theorem solution (γ : ℝ) (hγ0 : 0 < γ) (hγ2 : γ < 2) (n : ℕ) (hn : 0 < n)
    (δ ε : ℕ → ℝ) (hδ : ∀ j : ℕ, δ j = (2 : ℝ) ^ (-(2 * (j : ℝ) / γ)))
    (hε : ∀ j : ℕ, ε j =
      (1 / ((n : ℝ) * δ j ^ (2 * γ / (2 - γ)))) ^ (2 / (2 + 2 * γ / (2 - γ)))) :
    (∀ j : ℕ, ε j = (n : ℝ) ^ (γ / 2 - 1) * 4 ^ j) ∧
    (∀ j : ℕ, ε (j + 1) = 4 * ε j) ∧
    (∀ j : ℕ, (n : ℝ) * ε j / 2 = (n : ℝ) ^ (γ / 2) / 2 * 4 ^ j) ∧
    Summable (fun j : ℕ => Real.exp (-((n : ℝ) * ε j / 2))) ∧
    ∑' j : ℕ, Real.exp (-((n : ℝ) * ε j / 2)) ≤ 2 * Real.exp (-((n : ℝ) ^ (γ / 2) / 2)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h2g : 0 < 2 - γ := by linarith
  have hp : 2 / (2 + 2 * γ / (2 - γ)) = (2 - γ) / 2 := by
    field_simp; ring
  have hδpos : ∀ j, 0 < δ j := fun j => by rw [hδ]; positivity
  have h1 : ∀ j : ℕ, ε j = (n : ℝ) ^ (γ / 2 - 1) * 4 ^ j := by
    intro j
    rw [hε, hp, one_div, Real.inv_rpow (mul_pos hnpos (Real.rpow_pos_of_pos (hδpos j) _)).le,
      Real.mul_rpow hnpos.le (Real.rpow_pos_of_pos (hδpos j) _).le,
      ← Real.rpow_mul (hδpos j).le, hδ, ← Real.rpow_mul (by norm_num)]
    have e1 : 2 * γ / (2 - γ) * ((2 - γ) / 2) = γ := by field_simp
    rw [e1, show -(2 * (j : ℝ) / γ) * γ = -(2 * (j : ℝ)) by field_simp, mul_inv,
      ← Real.rpow_neg hnpos.le, ← Real.rpow_neg (by norm_num), neg_neg,
      show -((2 - γ) / 2) = γ / 2 - 1 by ring]
    congr 1
    rw [show (4 : ℝ) ^ j = (2 : ℝ) ^ ((2 * j : ℕ) : ℝ) by
      rw [Real.rpow_natCast, pow_mul]; norm_num]
    push_cast; ring_nf
  have h3 : ∀ j : ℕ, (n : ℝ) * ε j / 2 = (n : ℝ) ^ (γ / 2) / 2 * 4 ^ j := by
    intro j; rw [h1]
    have : (n : ℝ) * (n : ℝ) ^ (γ / 2 - 1) = (n : ℝ) ^ (γ / 2) := by
      rw [mul_comm, ← Real.rpow_add_one hnpos.ne']; ring_nf
    rw [← this]; ring
  set x : ℝ := (n : ℝ) ^ (γ / 2) / 2 with hx
  have hx : 1 / 2 ≤ x := by
    rw [hx]
    have : (1 : ℝ) ≤ (n : ℝ) ^ (γ / 2) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by linarith)
    linarith
  set ρ : ℝ := Real.exp (-(3 * x)) with hρ
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ ≤ 1 / 2 := by
    rw [hρ, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp (3 * x); linarith
  have hbd : ∀ j : ℕ, Real.exp (-((n : ℝ) * ε j / 2)) ≤ Real.exp (-x) * ρ ^ j := by
    intro j
    rw [h3, hρ, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hb : 1 + (j : ℝ) * 3 ≤ (1 + 3) ^ j := one_add_mul_le_pow (by norm_num) j
    norm_num at hb
    nlinarith
  have hgs : Summable (fun j : ℕ => Real.exp (-x) * ρ ^ j) :=
    (summable_geometric_of_lt_one hρ0 (by linarith)).mul_left _
  have hs : Summable (fun j : ℕ => Real.exp (-((n : ℝ) * ε j / 2))) :=
    Summable.of_nonneg_of_le (fun j => (Real.exp_pos _).le) hbd hgs
  refine ⟨h1, fun j => ?_, h3, hs, ?_⟩
  · rw [h1, h1, pow_succ]; ring
  · calc ∑' j : ℕ, Real.exp (-((n : ℝ) * ε j / 2)) ≤ ∑' j : ℕ, Real.exp (-x) * ρ ^ j :=
          hs.tsum_le_tsum hbd hgs
      _ = Real.exp (-x) * (1 - ρ)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 (by linarith)]
      _ ≤ Real.exp (-x) * 2 := by
          gcongr
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      _ = 2 * Real.exp (-x) := by ring
