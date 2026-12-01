-- Prove2me | solution 1 for collatz_inverse_run_chain_reach_and_height
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-11-30T21:31:46.384836+00:00
-- url     : https://prove2.me/submissions/45527e6f-854e-4b7f-bbba-11fc1ec6c743

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

private theorem forwardPair (u : ℕ) (hu : 0 < u) :
    collatzStep^[2] (2*u-1) = 3*u-1 := by
  change collatzStep (collatzStep (2*u-1)) = _
  have h₁ : collatzStep (2*u-1) = 6*u-2 := by
    simp only [collatzStep, Nat.even_iff]
    split <;> omega
  rw [h₁]
  simp only [collatzStep, Nat.even_iff]
  split <;> omega

private theorem forwardRun (h q : ℕ) (hq : 0 < q) :
    collatzStep^[2*h] (2^h*q-1) = 3^h*q-1 := by
  induction h generalizing q with
  | zero => simp
  | succ h ih =>
    have hu : 0 < 2^h*q := Nat.mul_pos (Nat.pow_pos (by decide)) hq
    have ha : 2^(h+1)*q = 2*(2^h*q) := by ring
    have hb : 3*(2^h*q) = 2^h*(3*q) := by ring
    have hc : 3^h*(3*q) = 3^(h+1)*q := by ring
    rw [show 2*(h+1) = 2*h+2 by omega, Function.iterate_add_apply, ha, forwardPair _ hu, hb,
        ih (3*q) (by omega), hc]

private theorem pureHalving (e y : ℕ) : collatzStep^[e] (2^e*y) = y := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h₁ : 2^(e+1)*y = 2*(2^e*y) := by ring
    have h₂ : ∀ v : ℕ, collatzStep (2*v) = v := by
      intro v
      simp only [collatzStep, Nat.even_iff]
      split <;> omega
    rw [Function.iterate_succ_apply, h₁, h₂, ih]

private theorem runHeight (A B h q : ℕ) (hAB : A ≤ B) (hcost : (3:ℕ)^A ≤ 2^B)
    (hq : 0 < q) : (3^h*q)^A ≤ (2^h*q)^B := by
  rw [mul_pow, mul_pow]
  have h₁ : (3^h)^A ≤ (2^h)^B := by
    simpa only [← pow_mul, Nat.mul_comm h] using Nat.pow_le_pow_left hcost h
  exact Nat.mul_le_mul h₁ (Nat.pow_le_pow_right hq hAB)

theorem solution (s A B : ℕ) (x e h q : ℕ → ℕ)
    (hAB : A ≤ B) (hcost : (3:ℕ)^A ≤ 2^B)
    (hchain : ∀ i < s, 0 < q i ∧ 2^(e i)*x i+1 = 3^(h i)*q i ∧
      x (i+1)+1 = 2^(h i)*q i) :
    collatzStep^[∑ i ∈ Finset.range s, (2*h i+e i)] (x s) = x 0 ∧
      ∀ i < s, (2^(e i)*x i+1)^(A^(s-i)) ≤ (x s+1)^(B^(s-i)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    obtain ⟨hpath, hbound⟩ := ih (fun i hi => hchain i (by omega))
    obtain ⟨hq, hleft, hright⟩ := hchain s (by omega)
    have hc : collatzStep^[e s + 2*h s] (x (s+1)) = x s := by
      rw [Function.iterate_add_apply, show x (s+1) = 2^(h s)*q s-1 by omega,
          forwardRun _ _ hq, show 3^(h s)*q s-1 = 2^(e s)*x s by omega, pureHalving]
    have hlast : (2^(e s)*x s+1)^A ≤ (x (s+1)+1)^B := by
      rw [hleft, hright]
      exact runHeight A B _ _ hAB hcost hq
    constructor
    · rw [Finset.sum_range_succ, Function.iterate_add_apply, Nat.add_comm (2*h s) (e s), hc, hpath]
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with his | rfl
      · have hys : x s + 1 ≤ 2^(e s)*x s + 1 := by
          have hpow : 1 ≤ 2^(e s) := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
          have hh := Nat.mul_le_mul_right (x s) hpow
          simpa using hh
        have hweak : (x s+1)^A ≤ (x (s+1)+1)^B :=
          (Nat.pow_le_pow_left hys A).trans hlast
        have h₁ := Nat.pow_le_pow_left (hbound i his) A
        have h₂ := Nat.pow_le_pow_left hweak (B^(s-i))
        rw [show s+1-i = (s-i)+1 by omega, pow_succ, pow_succ]
        simpa only [← pow_mul, Nat.mul_comm A (B^(s-i)), Nat.mul_comm B (B^(s-i))] using
          h₁.trans (by simpa only [← pow_mul, Nat.mul_comm A (B^(s-i)), Nat.mul_comm B (B^(s-i))] using h₂)
      · simpa using hlast
