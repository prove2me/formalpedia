-- Prove2me | solution 1 for SignOpNorm.lemma4_C1_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @mathandai2026
-- created : 2026-12-07T18:54:44.008664+00:00
-- url     : https://prove2.me/submissions/2d7b795c-5423-4101-aa69-eb9aa15bd12b

import Definitions.hex_5d.hex_b7.Def_SignOpNorm_Basic
open SignOpNorm

theorem solution (f : ℝ → ℝ) (hf : IsCk 1 f) (b : ℝ)
    (hb : ∀ x ∈ I, |iderivI 1 f x| ≤ b) :
    ∀ x ∈ I, ∀ y ∈ I,
      f y - f x = (∫ t in x..y, iderivI 1 f t) ∧ |f y - f x| ≤ b * |y - x| := by
  have hf' : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) f I := hf
  have hU : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by norm_num)
  have hdiff : DifferentiableOn ℝ f I := hf'.differentiableOn (by norm_num)
  -- `f'` (the derivative within `I`) is `derivWithin f I`, continuous on `I`.
  have hD : ∀ t, iderivI 1 f t = derivWithin f I t := fun t => by
    simp [iderivI, iteratedDerivWithin_one]
  have hDcont : ContinuousOn (iderivI 1 f) I :=
    (hf'.continuousOn_derivWithin hU (by norm_num)).congr (fun t _ => hD t)
  -- In the interior of `I`, the derivative within `I` is the two-sided derivative.
  have hderiv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f (iderivI 1 f t) t := by
    intro t ht
    rw [hD]
    exact ((hdiff t (Set.Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  -- Fundamental theorem of calculus for `x ≤ y` in `I`.
  have hFTC : ∀ x ∈ I, ∀ y ∈ I, x ≤ y → ∫ t in x..y, iderivI 1 f t = f y - f x := by
    intro x hx y hy hxy
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
    · exact hdiff.continuousOn.mono (Set.Icc_subset_Icc hx.1 hy.2)
    · intro t ht
      exact hderiv t ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hy.2⟩
    · apply ContinuousOn.intervalIntegrable
      apply hDcont.mono
      rw [Set.uIcc_of_le hxy]
      exact Set.Icc_subset_Icc hx.1 hy.2
  intro x hx y hy
  have heq : f y - f x = ∫ t in x..y, iderivI 1 f t := by
    rcases le_total x y with hxy | hyx
    · exact (hFTC x hx y hy hxy).symm
    · rw [intervalIntegral.integral_symm, hFTC y hy x hx hyx]
      ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y) (C := b)
    (f := iderivI 1 f) (fun t ht => by
      have htI : t ∈ I := Set.uIcc_subset_Icc hx hy (Set.uIoc_subset_uIcc ht)
      rw [Real.norm_eq_abs]
      exact hb t htI)
  rwa [Real.norm_eq_abs] at hle
