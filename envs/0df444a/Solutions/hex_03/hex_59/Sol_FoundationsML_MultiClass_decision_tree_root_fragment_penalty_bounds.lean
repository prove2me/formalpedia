-- Prove2me | solution 1 for FoundationsML.MultiClass.decision_tree_root_fragment_penalty_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:02:12.860137+00:00
-- url     : https://prove2.me/submissions/d574f7f0-c14d-4764-b4bc-600ece0d0882

import Mathlib

open Finset

namespace MMGJAux

/-- Jensen / Cauchy–Schwarz: `∑ (s_v/n) √(x_v/s_v) ≤ √(∑ x_v / n)` when `∑ s_v = n`. -/
lemma jensen_term {ι : Type*} (R : Finset ι) (n : ℝ) (hn : 0 < n) (s x : ι → ℝ)
    (hs : ∀ v ∈ R, 0 < s v) (hx : ∀ v ∈ R, 0 ≤ x v) (hsum : ∑ v ∈ R, s v = n) :
    ∑ v ∈ R, s v / n * Real.sqrt (x v / s v) ≤ Real.sqrt ((∑ v ∈ R, x v) / n) := by
  have e : ∀ v ∈ R, s v / n * Real.sqrt (x v / s v) =
      (Real.sqrt (s v) * Real.sqrt (x v)) / n := by
    intro v hv
    have h0 := hs v hv
    have h1 : 0 < Real.sqrt (s v) := Real.sqrt_pos.2 h0
    rw [Real.sqrt_div (hx v hv)]
    have h2 := Real.mul_self_sqrt h0.le
    field_simp
    rw [pow_two, h2]; ring
  rw [sum_congr rfl e, ← sum_div]
  have cs := Real.sum_mul_le_sqrt_mul_sqrt R (fun v => Real.sqrt (s v)) (fun v => Real.sqrt (x v))
  have e1 : ∑ v ∈ R, Real.sqrt (s v) ^ 2 = n := by
    rw [← hsum]; exact sum_congr rfl fun v hv => Real.sq_sqrt (hs v hv).le
  have e2 : ∑ v ∈ R, Real.sqrt (x v) ^ 2 = ∑ v ∈ R, x v :=
    sum_congr rfl fun v hv => Real.sq_sqrt (hx v hv)
  rw [e1, e2] at cs
  have hX : 0 ≤ ∑ v ∈ R, x v := sum_nonneg hx
  calc (∑ v ∈ R, Real.sqrt (s v) * Real.sqrt (x v)) / n
      ≤ Real.sqrt n * Real.sqrt (∑ v ∈ R, x v) / n := div_le_div_of_nonneg_right cs hn.le
    _ = Real.sqrt ((∑ v ∈ R, x v) / n) := by
      rw [Real.sqrt_div hX]
      have h1 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
      have h2 := Real.mul_self_sqrt hn.le
      field_simp
      rw [pow_two, h2]; ring

end MMGJAux

open MMGJAux

theorem solution {ι : Type*} (R : Finset ι) (n L Ttot : ℝ) (hn : 0 < n) (hL : 0 ≤ L)
    (s a t : ι → ℝ) (hs : ∀ v ∈ R, 0 < s v) (ha : ∀ v ∈ R, 0 ≤ a v) (ht : ∀ v ∈ R, 0 ≤ t v)
    (hsum : ∑ v ∈ R, s v = n) :
    -- the bound `f(T,S,R,δ)` of Theorem 3, with `L = ln(2/δ)`
    let f : ℝ := ∑ v ∈ R, s v / n * (Real.sqrt (Real.log 2 * t v / (2 * s v)) +
      2 * (Real.sqrt (a v / s v) + a v / s v) + 2 * (Real.sqrt (L / s v) + L / s v))
    -- Jensen upper bound
    ((∑ v ∈ R, t v ≤ Ttot) →
      f ≤ Real.sqrt (Real.log 2 * Ttot / (2 * n)) +
        2 * (Real.sqrt ((∑ v ∈ R, a v) / n) + (∑ v ∈ R, a v) / n) +
        2 * (Real.sqrt (R.card * L / n) + R.card * L / n)) ∧
    -- lower bound for reasonably pruned trees
    ((∀ v ∈ R, Real.log 2 * t v / (2 * s v) ≤ 1) → Ttot ≤ ∑ v ∈ R, (t v + a v) →
      Real.log 2 * Ttot / (2 * n) ≤ f) := by
  intro f
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl2' : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  -- split `f` into its five pieces
  have hsplit : f = ∑ v ∈ R, s v / n * Real.sqrt ((Real.log 2 * t v / 2) / s v) +
      2 * ∑ v ∈ R, s v / n * Real.sqrt (a v / s v) + 2 * ∑ v ∈ R, s v / n * (a v / s v) +
      2 * ∑ v ∈ R, s v / n * Real.sqrt (L / s v) + 2 * ∑ v ∈ R, s v / n * (L / s v) := by
    simp only [f, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    have : Real.log 2 * t v / (2 * s v) = (Real.log 2 * t v / 2) / s v := by ring
    rw [this]; ring
  have lin : ∀ x : ι → ℝ, ∑ v ∈ R, s v / n * (x v / s v) = (∑ v ∈ R, x v) / n := by
    intro x
    rw [sum_div]
    refine sum_congr rfl fun v hv => ?_
    have := (hs v hv).ne'
    field_simp
  refine ⟨fun hT => ?_, fun hrp hT => ?_⟩
  · rw [hsplit, lin a, lin (fun _ => L)]
    have j1 := jensen_term R n hn s (fun v => Real.log 2 * t v / 2) hs
      (fun v hv => by have := ht v hv; positivity) hsum
    have j2 := jensen_term R n hn s a hs ha hsum
    have j3 := jensen_term R n hn s (fun _ => L) hs (fun _ _ => hL) hsum
    simp only [sum_const, nsmul_eq_mul] at j1 j2 j3 ⊢
    have m1 : Real.sqrt ((∑ v ∈ R, Real.log 2 * t v / 2) / n) ≤
        Real.sqrt (Real.log 2 * Ttot / (2 * n)) := by
      apply Real.sqrt_le_sqrt
      rw [← sum_div, ← mul_sum, div_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT hl2) (by positivity)
    linarith
  · -- termwise lower bound
    have hterm : ∀ v ∈ R, Real.log 2 * (t v + a v) / (2 * n) ≤
        s v / n * (Real.sqrt (Real.log 2 * t v / (2 * s v)) +
          2 * (Real.sqrt (a v / s v) + a v / s v) + 2 * (Real.sqrt (L / s v) + L / s v)) := by
      intro v hv
      have sv := hs v hv; have av := ha v hv; have tv := ht v hv
      set y := Real.log 2 * t v / (2 * s v) with hy
      have y0 : 0 ≤ y := by positivity
      have y1 : y ≤ Real.sqrt y := by
        rw [Real.le_sqrt y0 y0]; nlinarith [hrp v hv]
      have h3 : 0 ≤ Real.sqrt (a v / s v) := Real.sqrt_nonneg _
      have h4 : 0 ≤ Real.sqrt (L / s v) + L / s v := by positivity
      have h5 : Real.log 2 / 2 * (a v / s v) ≤ 2 * (a v / s v) := by
        have : 0 ≤ a v / s v := by positivity
        nlinarith
      have key : Real.log 2 * (t v + a v) / (2 * n) = s v / n * (y + Real.log 2 / 2 * (a v / s v)) := by
        rw [hy]; field_simp
      rw [key]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith
    have hsum2 := sum_le_sum hterm
    rw [← sum_div, ← mul_sum] at hsum2
    have : Real.log 2 * Ttot / (2 * n) ≤ (Real.log 2 * ∑ v ∈ R, (t v + a v)) / (2 * n) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT hl2) (by positivity)
    exact this.trans hsum2
