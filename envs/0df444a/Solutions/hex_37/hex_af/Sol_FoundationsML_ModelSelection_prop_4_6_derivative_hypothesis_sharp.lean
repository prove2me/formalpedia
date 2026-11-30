-- Prove2me | solution 1 for FoundationsML.ModelSelection.prop_4_6_derivative_hypothesis_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:55:43.293126+00:00
-- url     : https://prove2.me/submissions/0f10b807-ab96-443a-82df-224ee53ea3e5

import Mathlib

open Asymptotics Filter Topology

theorem solution :
    (ConvexOn ℝ Set.univ (fun u : ℝ => max 0 u) ∧ Monotone (fun u : ℝ => max 0 u) ∧
      ¬ DifferentiableAt ℝ (fun u : ℝ => max 0 u) 0 ∧
      ∀ η : ℝ, η ∈ Set.Icc (0 : ℝ) 1 → ∀ v : ℝ,
        η * max 0 (-(0 : ℝ)) + (1 - η) * max 0 (0 : ℝ) ≤ η * max 0 (-v) + (1 - η) * max 0 v) ∧
    (ConvexOn ℝ Set.univ (fun u : ℝ => (max 0 u) ^ 2) ∧ Monotone (fun u : ℝ => (max 0 u) ^ 2) ∧
      HasDerivAt (fun u : ℝ => (max 0 u) ^ 2) 0 0 ∧
      ∀ η : ℝ, η ∈ Set.Icc (0 : ℝ) 1 → ∀ v : ℝ,
        η * (max 0 (-(0 : ℝ))) ^ 2 + (1 - η) * (max 0 (0 : ℝ)) ^ 2 ≤
          η * (max 0 (-v)) ^ 2 + (1 - η) * (max 0 v) ^ 2) := by
  have hconv : ConvexOn ℝ Set.univ (fun u : ℝ => max 0 u) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have h1 : 0 ≤ a * max 0 x + b * max 0 y := by positivity
    have h2 : a * x + b * y ≤ a * max 0 x + b * max 0 y := by
      have := mul_le_mul_of_nonneg_left (le_max_right 0 x) ha
      have := mul_le_mul_of_nonneg_left (le_max_right 0 y) hb
      linarith
    exact max_le h1 h2
  have hmono : Monotone (fun u : ℝ => max 0 u) := fun x y hxy => max_le_max le_rfl hxy
  have hnn : ∀ u : ℝ, 0 ≤ max 0 u := fun u => le_max_left _ _
  refine ⟨⟨hconv, hmono, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro hd
    apply not_differentiableAt_abs_zero
    have he : (abs : ℝ → ℝ) = fun u => 2 * max 0 u - u := by
      funext u
      rcases le_total 0 u with h | h
      · rw [abs_of_nonneg h, max_eq_right h]; ring
      · rw [abs_of_nonpos h, max_eq_left h]; ring
    rw [he]
    exact (hd.const_mul 2).sub differentiableAt_id
  · intro η hη v
    simp only [neg_zero, max_self, mul_zero, add_zero]
    have := hnn (-v)
    have := hnn v
    have := hη.1
    have : 0 ≤ 1 - η := by linarith [hη.2]
    positivity
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have hc := hconv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hc
    set p := max 0 x
    set q := max 0 y
    have h0 : 0 ≤ max 0 (a * x + b * y) := le_max_left _ _
    have hsq : (max 0 (a * x + b * y)) ^ 2 ≤ (a * p + b * q) ^ 2 := pow_le_pow_left₀ h0 hc 2
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p - q))]
  · exact fun x y hxy => pow_le_pow_left₀ (hnn x) (hmono hxy) 2
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, smul_zero]
    have h1 : (fun h : ℝ => (max 0 h) ^ 2) =O[𝓝 0] (fun h : ℝ => h ^ 2) := by
      refine IsBigO.of_bound 1 (Eventually.of_forall fun h => ?_)
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (sq_nonneg _)]
      rcases le_total 0 h with hh | hh
      · rw [max_eq_right hh]
      · rw [max_eq_left hh]; nlinarith [sq_nonneg h]
    exact h1.trans_isLittleO (isLittleO_pow_id (by norm_num))
  · intro η hη v
    simp only [neg_zero, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero]
    have := hη.1
    have : 0 ≤ 1 - η := by linarith [hη.2]
    positivity
