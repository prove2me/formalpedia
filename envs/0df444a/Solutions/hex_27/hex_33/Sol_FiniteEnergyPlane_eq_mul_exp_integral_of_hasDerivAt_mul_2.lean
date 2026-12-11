-- Prove2me | solution 2 for FiniteEnergyPlane.eq_mul_exp_integral_of_hasDerivAt_mul
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T16:12:57.499112+00:00
-- url     : https://prove2.me/submissions/007b3b5c-1f96-4510-a0d4-23a61bd87682

import Mathlib



namespace FiniteEnergyPlane

theorem gblae_ode {f d : ℝ → ℝ}
    (hf : ∀ s, HasDerivAt f (d s * f s) s) (hd : Continuous d) (T : ℝ) :
    f T = f 0 * Real.exp (∫ s in (0 : ℝ)..T, d s) := by
  set I : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, d s with hI
  have hId : ∀ u, HasDerivAt I (d u) u := fun u => (hd.integral_hasStrictDerivAt 0 u).hasDerivAt
  set g : ℝ → ℝ := fun u => f u * Real.exp (-I u) with hg
  have hgd : ∀ u, HasDerivAt g 0 u := by
    intro u
    have h : HasDerivAt g (d u * f u * Real.exp (-I u) + f u * (Real.exp (-I u) * -d u)) u :=
      (hf u).mul ((hId u).neg.exp)
    convert h using 1
    ring
  have hconst : g T = g 0 := is_const_of_deriv_eq_zero
    (fun u => (hgd u).differentiableAt) (fun u => (hgd u).deriv) T 0
  have hI0 : I 0 = 0 := by simp [hI]
  simp only [hg, hI0, neg_zero, Real.exp_zero, mul_one] at hconst
  rw [← hconst, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution {f d : ℝ → ℝ}
    (hf : ∀ s, HasDerivAt f (d s * f s) s) (hd : Continuous d) (T : ℝ) :
    f T = f 0 * Real.exp (∫ s in (0 : ℝ)..T, d s) :=
  gblae_ode hf hd T
