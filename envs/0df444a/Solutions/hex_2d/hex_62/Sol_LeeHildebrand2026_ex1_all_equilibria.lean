-- Prove2me | solution 1 for LeeHildebrand2026.ex1_all_equilibria
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:26:44.914985+00:00
-- url     : https://prove2.me/submissions/e3b92367-a941-4595-8811-02b8b6d5760a

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib

open Finset LeeHildebrand2026

namespace LeeHildebrand2026.Ex1All

/-- The arithmetic core: best-response inequalities plus the value identities force one of the
three equilibria. `V` and `W` are the equilibrium payoffs of players 1 and 2. -/
theorem core (x0 x1 x2 x3 y0 y1 y2 y3 V W : ℝ)
    (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (hxs : x0 + x1 + x2 + x3 = 1)
    (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hy3 : 0 ≤ y3) (hys : y0 + y1 + y2 + y3 = 1)
    (hV : V = x0 * 0 + x1 * (-y0 + 5 * y1 - y2 - y3) + x2 * (2 * y0 + 2 * y1 + 2 * y3)
      + x3 * (y0 + y1 + y2 + 7 * y3))
    (hW : W = y0 * 0 + y1 * (3 * x1) + y2 * (x0 + x1 + 5 * x2 + x3)
      + y3 * (4 * x0 + 4 * x1 + 4 * x2 - 2 * x3))
    (a0 : 0 ≤ V) (a1 : -y0 + 5 * y1 - y2 - y3 ≤ V) (a2 : 2 * y0 + 2 * y1 + 2 * y3 ≤ V)
    (a3 : y0 + y1 + y2 + 7 * y3 ≤ V)
    (b0 : 0 ≤ W) (b1 : 3 * x1 ≤ W) (b2 : x0 + x1 + 5 * x2 + x3 ≤ W)
    (b3 : 4 * x0 + 4 * x1 + 4 * x2 - 2 * x3 ≤ W) :
    (x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 1 ∧ y0 = 0 ∧ y1 = 0 ∧ y2 = 1 ∧ y3 = 0) ∨
    (x0 = 0 ∧ x1 = 1 / 3 ∧ x2 = 0 ∧ x3 = 2 / 3 ∧ y0 = 0 ∧ y1 = 1 / 3 ∧ y2 = 2 / 3 ∧ y3 = 0) ∨
    (x0 = 0 ∧ x1 = 2 / 3 ∧ x2 = 0 ∧ x3 = 1 / 3 ∧ y0 = 0 ∧ y1 = 2 / 3 ∧ y2 = 0 ∧ y3 = 1 / 3) := by
  -- complementary slackness for player 1
  have p0 := mul_nonneg hx0 (sub_nonneg.2 a0)
  have p1 := mul_nonneg hx1 (sub_nonneg.2 a1)
  have p2 := mul_nonneg hx2 (sub_nonneg.2 a2)
  have p3 := mul_nonneg hx3 (sub_nonneg.2 a3)
  have ps : x0 * (V - 0) + x1 * (V - (-y0 + 5 * y1 - y2 - y3))
      + x2 * (V - (2 * y0 + 2 * y1 + 2 * y3)) + x3 * (V - (y0 + y1 + y2 + 7 * y3)) = 0 := by
    have e : x0 * (V - 0) + x1 * (V - (-y0 + 5 * y1 - y2 - y3))
        + x2 * (V - (2 * y0 + 2 * y1 + 2 * y3)) + x3 * (V - (y0 + y1 + y2 + 7 * y3))
        = V * (x0 + x1 + x2 + x3) - (x0 * 0 + x1 * (-y0 + 5 * y1 - y2 - y3)
          + x2 * (2 * y0 + 2 * y1 + 2 * y3) + x3 * (y0 + y1 + y2 + 7 * y3)) := by ring
    rw [e, hxs, ← hV]; ring
  have z0 : x0 * (V - 0) = 0 := by linarith
  have z1 : x1 * (V - (-y0 + 5 * y1 - y2 - y3)) = 0 := by linarith
  have z2 : x2 * (V - (2 * y0 + 2 * y1 + 2 * y3)) = 0 := by linarith
  have z3 : x3 * (V - (y0 + y1 + y2 + 7 * y3)) = 0 := by linarith
  -- complementary slackness for player 2
  have q0 := mul_nonneg hy0 (sub_nonneg.2 b0)
  have q1 := mul_nonneg hy1 (sub_nonneg.2 b1)
  have q2 := mul_nonneg hy2 (sub_nonneg.2 b2)
  have q3 := mul_nonneg hy3 (sub_nonneg.2 b3)
  have qs : y0 * (W - 0) + y1 * (W - 3 * x1) + y2 * (W - (x0 + x1 + 5 * x2 + x3))
      + y3 * (W - (4 * x0 + 4 * x1 + 4 * x2 - 2 * x3)) = 0 := by
    have e : y0 * (W - 0) + y1 * (W - 3 * x1) + y2 * (W - (x0 + x1 + 5 * x2 + x3))
        + y3 * (W - (4 * x0 + 4 * x1 + 4 * x2 - 2 * x3))
        = W * (y0 + y1 + y2 + y3) - (y0 * 0 + y1 * (3 * x1) + y2 * (x0 + x1 + 5 * x2 + x3)
          + y3 * (4 * x0 + 4 * x1 + 4 * x2 - 2 * x3)) := by ring
    rw [e, hys, ← hW]; ring
  have w0 : y0 * (W - 0) = 0 := by linarith
  have w1 : y1 * (W - 3 * x1) = 0 := by linarith
  have w2 : y2 * (W - (x0 + x1 + 5 * x2 + x3)) = 0 := by linarith
  have w3 : y3 * (W - (4 * x0 + 4 * x1 + 4 * x2 - 2 * x3)) = 0 := by linarith
  clear p0 p1 p2 p3 ps q0 q1 q2 q3 qs hV hW
  -- t0 is never a best response for either player
  have hx00 : x0 = 0 := by
    rcases mul_eq_zero.1 z0 with h | h
    · exact h
    · exfalso; linarith
  have hy00 : y0 = 0 := by
    rcases mul_eq_zero.1 w0 with h | h
    · exact h
    · exfalso; linarith
  clear z0 w0
  subst hx00 hy00
  rcases mul_eq_zero.1 z1 with h1 | h1 <;> rcases mul_eq_zero.1 z2 with h2 | h2 <;>
    rcases mul_eq_zero.1 z3 with h3 | h3 <;> rcases mul_eq_zero.1 w1 with k1 | k1 <;>
    rcases mul_eq_zero.1 w2 with k2 | k2 <;> rcases mul_eq_zero.1 w3 with k3 | k3 <;>
    clear z1 z2 z3 w1 w2 w3 <;>
    first
      | (exfalso; linarith)
      | (left; refine ⟨rfl, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩ <;> linarith)
      | (right; left; refine ⟨rfl, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩ <;> linarith)
      | (right; right; refine ⟨rfl, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩ <;> linarith)

theorem mixed_vec (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a + b + c + d = 1) : IsMixed ![a, b, c, d] := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simpa
  · simpa [Fin.sum_univ_four] using hs

theorem payoffA_eq (x y : Fin 4 → ℝ) :
    payoff ex1A x y = x 0 * 0 + x 1 * (-y 0 + 5 * y 1 - y 2 - y 3)
      + x 2 * (2 * y 0 + 2 * y 1 + 2 * y 3) + x 3 * (y 0 + y 1 + y 2 + 7 * y 3) := by
  simp [payoff, ex1A, Fin.sum_univ_four]
  ring

theorem payoffB_eq (x y : Fin 4 → ℝ) :
    payoff ex1B x y = y 0 * 0 + y 1 * (3 * x 1) + y 2 * (x 0 + x 1 + 5 * x 2 + x 3)
      + y 3 * (4 * x 0 + 4 * x 1 + 4 * x 2 - 2 * x 3) := by
  simp [payoff, ex1B, Fin.sum_univ_four]
  ring

theorem vec_eq (x : Fin 4 → ℝ) (a b c d : ℝ) (h0 : x 0 = a) (h1 : x 1 = b) (h2 : x 2 = c)
    (h3 : x 3 = d) : x = ![a, b, c, d] := by
  ext i; fin_cases i <;> simpa

end LeeHildebrand2026.Ex1All

open LeeHildebrand2026.Ex1All

theorem solution (x y : Fin 4 → ℝ) :
    IsNash ex1A ex1B x y ↔
      (x = ![0, 0, 0, 1] ∧ y = ![0, 0, 1, 0]) ∨
      (x = ![0, 1/3, 0, 2/3] ∧ y = ![0, 1/3, 2/3, 0]) ∨
      (x = ![0, 2/3, 0, 1/3] ∧ y = ![0, 2/3, 0, 1/3]) := by
  constructor
  · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, hA, hB⟩
    rw [Fin.sum_univ_four] at hx1 hy1
    have a0 := hA ![1, 0, 0, 0] (mixed_vec _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    have a1 := hA ![0, 1, 0, 0] (mixed_vec _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    have a2 := hA ![0, 0, 1, 0] (mixed_vec _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    have a3 := hA ![0, 0, 0, 1] (mixed_vec _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    have b0 := hB ![1, 0, 0, 0] (mixed_vec _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    have b1 := hB ![0, 1, 0, 0] (mixed_vec _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    have b2 := hB ![0, 0, 1, 0] (mixed_vec _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    have b3 := hB ![0, 0, 0, 1] (mixed_vec _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    rw [payoffA_eq ![1, 0, 0, 0] y] at a0
    rw [payoffA_eq ![0, 1, 0, 0] y] at a1
    rw [payoffA_eq ![0, 0, 1, 0] y] at a2
    rw [payoffA_eq ![0, 0, 0, 1] y] at a3
    rw [payoffB_eq x ![1, 0, 0, 0]] at b0
    rw [payoffB_eq x ![0, 1, 0, 0]] at b1
    rw [payoffB_eq x ![0, 0, 1, 0]] at b2
    rw [payoffB_eq x ![0, 0, 0, 1]] at b3
    simp at a0 a1 a2 a3 b0 b1 b2 b3
    have key := core (x 0) (x 1) (x 2) (x 3) (y 0) (y 1) (y 2) (y 3)
      (payoff ex1A x y) (payoff ex1B x y)
      (hx0 0) (hx0 1) (hx0 2) (hx0 3) hx1 (hy0 0) (hy0 1) (hy0 2) (hy0 3) hy1
      (payoffA_eq x y) (payoffB_eq x y)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    rcases key with ⟨h0, h1, h2, h3, k0, k1, k2, k3⟩ | ⟨h0, h1, h2, h3, k0, k1, k2, k3⟩ |
      ⟨h0, h1, h2, h3, k0, k1, k2, k3⟩
    · exact Or.inl ⟨vec_eq x _ _ _ _ h0 h1 h2 h3, vec_eq y _ _ _ _ k0 k1 k2 k3⟩
    · exact Or.inr (Or.inl ⟨vec_eq x _ _ _ _ h0 h1 h2 h3, vec_eq y _ _ _ _ k0 k1 k2 k3⟩)
    · exact Or.inr (Or.inr ⟨vec_eq x _ _ _ _ h0 h1 h2 h3, vec_eq y _ _ _ _ k0 k1 k2 k3⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    all_goals
      refine ⟨mixed_vec _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        mixed_vec _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_, ?_⟩
    all_goals
      rintro z ⟨hz0, hz1⟩
      rw [Fin.sum_univ_four] at hz1
      have z0 := hz0 0
      have z1 := hz0 1
      have z2 := hz0 2
      have z3 := hz0 3
      simp only [payoffA_eq, payoffB_eq]
      simp
      linarith
