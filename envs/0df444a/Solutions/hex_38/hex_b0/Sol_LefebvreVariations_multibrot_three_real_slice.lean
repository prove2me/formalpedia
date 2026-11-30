-- Prove2me | solution 1 for LefebvreVariations.multibrot_three_real_slice
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-11-29T19:13:05.21815+00:00
-- url     : https://prove2.me/submissions/0458a33d-456e-4e14-805d-817c79732952

import Mathlib
import Definitions.hex_8f.hex_17.Def_mandelbrot_sets

set_option autoImplicit false

open Topology Set Function Filter Bornology Metric

namespace MultiAux

/-- The real orbit of `0` under `x ↦ xⁿ + c`. -/
def orb (n : ℕ) (c : ℝ) (k : ℕ) : ℝ := (fun x : ℝ => x ^ n + c)^[k] 0

theorem orb_zero (n : ℕ) (c : ℝ) : orb n c 0 = 0 := rfl

theorem orb_succ (n : ℕ) (c : ℝ) (k : ℕ) : orb n c (k + 1) = orb n c k ^ n + c := by
  unfold orb
  rw [Function.iterate_succ_apply']

theorem complex_orb (n : ℕ) (c : ℝ) (k : ℕ) :
    (fun z : ℂ => z ^ n + (c : ℂ))^[k] 0 = ((orb n c k : ℝ) : ℂ) := by
  induction k with
  | zero => simp [orb]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, orb_succ]
    push_cast
    rfl

/-- Membership in the Multibrot set for a real parameter, in terms of the real orbit. -/
theorem mem_iff (n : ℕ) (c : ℝ) :
    (c : ℂ) ∈ Mandelbrot.multibrotSet n ↔ ¬ Tendsto (fun k => |orb n c k|) atTop atTop := by
  show ¬ Tendsto (fun k ↦ (fun z : ℂ ↦ z ^ n + (c : ℂ))^[k] 0) atTop (cobounded ℂ) ↔ _
  rw [← tendsto_norm_atTop_iff_cobounded]
  have h : (fun k => ‖(fun z : ℂ ↦ z ^ n + (c : ℂ))^[k] 0‖) = fun k => |orb n c k| := by
    funext k
    rw [complex_orb, Complex.norm_real, Real.norm_eq_abs]
  rw [h]

/-- The interval `[-p, p]` is invariant when `|c| ≤ p - pⁿ`. -/
theorem bounded_of_abs_le (n : ℕ) {p c : ℝ} (hp : 0 ≤ p) (hc : |c| ≤ p - p ^ n) :
    ∀ k, |orb n c k| ≤ p := by
  intro k
  induction k with
  | zero =>
    rw [orb_zero, abs_zero]
    exact hp
  | succ k ih =>
    rw [orb_succ]
    calc |orb n c k ^ n + c| ≤ |orb n c k ^ n| + |c| := abs_add_le _ _
      _ = |orb n c k| ^ n + |c| := by rw [abs_pow]
      _ ≤ p ^ n + (p - p ^ n) := add_le_add (pow_le_pow_left₀ (abs_nonneg _) ih n) hc
      _ = p := by ring

/-- Above the maximum of `x - xⁿ` on `[0, ∞)` the orbit grows linearly. -/
theorem escape_of_gt (n : ℕ) {M c : ℝ} (htan : ∀ x : ℝ, 0 ≤ x → x - x ^ n ≤ M) (h : M < c) :
    Tendsto (fun k => |orb n c k|) atTop atTop := by
  have hδ : 0 < c - M := by linarith
  have key : ∀ k : ℕ, (k : ℝ) * (c - M) ≤ orb n c k := by
    intro k
    induction k with
    | zero => simp [orb_zero]
    | succ k ih =>
      rw [orb_succ]
      push_cast
      have hx : 0 ≤ orb n c k := le_trans (by positivity) ih
      have := htan (orb n c k) hx
      linarith
  have ht : Tendsto (fun k => orb n c k) atTop atTop :=
    tendsto_atTop_mono key (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
  exact tendsto_abs_atTop_atTop.comp ht

/-- Odd symmetry of the orbit. -/
theorem orb_neg {n : ℕ} (hodd : Odd n) (c : ℝ) (k : ℕ) : orb n (-c) k = -orb n c k := by
  induction k with
  | zero => simp [orb_zero]
  | succ k ih =>
    rw [orb_succ, orb_succ, ih, hodd.neg_pow]
    ring

/-- The real slice for odd `n`, given the tangency point `p`. -/
theorem main {n : ℕ} (hodd : Odd n) {p M : ℝ} (hp : 0 ≤ p)
    (htan : ∀ x : ℝ, 0 ≤ x → x - x ^ n ≤ p - p ^ n) (hM : M = p - p ^ n) :
    {x : ℝ | (x : ℂ) ∈ Mandelbrot.multibrotSet n} = Set.Icc (-M) M := by
  subst hM
  ext c
  rw [Set.mem_ofPred_eq, mem_iff, Set.mem_Icc]
  constructor
  · intro h
    by_contra hcon
    rw [not_and_or, not_le, not_le] at hcon
    rcases hcon with hlt | hgt
    · apply h
      have h' := escape_of_gt n htan (c := -c) (by linarith)
      have e : (fun k => |orb n (-c) k|) = fun k => |orb n c k| := by
        funext k
        rw [orb_neg hodd, abs_neg]
      rwa [e] at h'
    · exact h (escape_of_gt n htan hgt)
  · rintro ⟨h1, h2⟩ ht
    obtain ⟨k, hk⟩ := (ht.eventually (eventually_ge_atTop (p + 1))).exists
    have := bounded_of_abs_le n hp (abs_le.2 ⟨h1, h2⟩) k
    linarith

end MultiAux

open MultiAux in
theorem solution :
    {x : ℝ | (x : ℂ) ∈ Mandelbrot.multibrotSet 3} =
      Set.Icc (-(2 / (3 * Real.sqrt 3))) (2 / (3 * Real.sqrt 3)) := by
  set r : ℝ := Real.sqrt 3 with hrdef
  have hr0 : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hr2 : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : (0 : ℝ) ≤ 1 / r := by positivity
  -- the tangency point `p = 1/√3` satisfies `3 p² = 1`
  have h3 : 3 * (1 / r) ^ 2 = 1 := by
    rw [div_pow, one_pow, hr2]
    norm_num
  have hM : 2 / (3 * r) = 1 / r - (1 / r) ^ 3 := by
    have e : (1 / r) ^ 3 = 1 / (3 * r) := by
      rw [div_pow, one_pow, show r ^ 3 = 3 * r by rw [pow_succ, hr2]]
    rw [e]
    field_simp
    ring
  refine main (by decide) hp ?_ hM
  intro x hx
  have t : 0 ≤ (x - 1 / r) ^ 2 * (x + 2 * (1 / r)) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have e : x ^ 3 - x + 1 / r - (1 / r) ^ 3 =
      (x - 1 / r) ^ 2 * (x + 2 * (1 / r)) + (3 * (1 / r) ^ 2 - 1) * (x - 1 / r) := by ring
  rw [h3, sub_self, zero_mul, add_zero] at e
  linarith


