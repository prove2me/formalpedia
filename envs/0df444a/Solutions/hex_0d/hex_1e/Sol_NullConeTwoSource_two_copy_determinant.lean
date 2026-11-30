-- Prove2me | solution 1 for NullConeTwoSource.two_copy_determinant
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T09:02:38.592772+00:00
-- url     : https://prove2.me/submissions/498a4936-7619-418e-b388-71a604103c6e

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped ComplexConjugate

namespace NullConeTwoSource

/-- The two-label alternating overlap records the phase-sensitive cross term. -/
theorem wedge_kernel (a b c d : ℂ) :
    ‖a*d-b*c‖^2 = ‖a‖^2*‖d‖^2 + ‖b‖^2*‖c‖^2 -
      2*((a*conj b).re*(c*conj d).re + (a*conj b).im*(c*conj d).im) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Exact two-copy Gram determinant for every finite weighted quadrature. -/
theorem two_copy_determinant {ι : Type*} (s : Finset ι)
    (p : ι → ℝ) (a b : ι → ℂ) :
    (∑ i ∈ s, ∑ j ∈ s, p i * p j * ‖a i*b j-b i*a j‖^2) =
    2*((∑ i ∈ s, p i*‖a i‖^2)*(∑ i ∈ s, p i*‖b i‖^2) -
      ((∑ i ∈ s, p i*(a i*conj (b i)).re)^2 +
       (∑ i ∈ s, p i*(a i*conj (b i)).im)^2)) := by
  let u := fun i => p i*‖a i‖^2
  let v := fun i => p i*‖b i‖^2
  let c := fun i => p i*(a i*conj (b i)).re
  let d := fun i => p i*(a i*conj (b i)).im
  have bil (f g : ι → ℝ) :
      (∑ i ∈ s, ∑ j ∈ s, f i*g j) = (∑ i ∈ s, f i)*(∑ j ∈ s, g j) := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, (u i*v j + v i*u j -
        (c i*c j + d i*d j) - (c i*c j + d i*d j)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [wedge_kernel]
      dsimp [u,v,c,d]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        bil u v, bil v u, bil c c, bil d d]
      dsimp [u,v,c,d]
      ring

end NullConeTwoSource

theorem solution {ι : Type*} (s : Finset ι)
    (p : ι → ℝ) (a b : ι → ℂ) :
    (∑ i ∈ s, ∑ j ∈ s, p i * p j * ‖a i*b j-b i*a j‖^2) =
    2*((∑ i ∈ s, p i*‖a i‖^2)*(∑ i ∈ s, p i*‖b i‖^2) -
      ((∑ i ∈ s, p i*(a i*conj (b i)).re)^2 +
       (∑ i ∈ s, p i*(a i*conj (b i)).im)^2)) := by
  exact NullConeTwoSource.two_copy_determinant s p a b
