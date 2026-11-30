-- Prove2me | solution 1 for Auto.aux_mainBumpOne_deriv_eq_zero_of_eq_one_on_Icc
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:45:44.810045+00:00
-- url     : https://prove2.me/submissions/21b12701-6fac-4e5c-8d3e-973a1859d60a

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(F : ℝ → ℂ) (x : ℝ) (hx : |x| < 1 / 2)
    (hF : ∀ y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), F y = 1) :
    deriv F x = 0 := by
  have hmem : Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∈ nhds x := by
    rw [abs_lt] at hx
    exact Icc_mem_nhds hx.1 hx.2
  have heq : F =ᶠ[nhds x] fun _ => (1 : ℂ) := Filter.eventually_of_mem hmem (fun y hy => hF y hy)
  rw [heq.deriv_eq]
  simp
