-- Prove2me | solution 1 for Auto.aux_gaussianEstimate_iteratedDeriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:49:40.665472+00:00
-- url     : https://prove2.me/submissions/f9f6df21-4f4a-4b46-90cc-e1b5b0e840fa

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_e7.hex_88.Thm_Auto_aux_gaussianEstimate_polynomial_recurrence

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ => Real.exp (Real.pi * y ^ 2)) x =
      aux_gaussianEstimate_polynomial n x * Real.exp (Real.pi * x ^ 2) := by
  induction n generalizing x with
  | zero =>
      simp [aux_gaussianEstimate_polynomial, aux_gaussianEstimate_coeff]
  | succ n ih =>
      rw [iteratedDeriv_succ]
      have hih : iteratedDeriv n (fun y : ℝ => Real.exp (Real.pi * y ^ 2)) =
          fun y => aux_gaussianEstimate_polynomial n y * Real.exp (Real.pi * y ^ 2) :=
        funext ih
      rw [hih]
      have hP : DifferentiableAt ℝ (aux_gaussianEstimate_polynomial n) x := by
        unfold aux_gaussianEstimate_polynomial
        fun_prop
      have hInner : HasDerivAt (fun y : ℝ => Real.pi * y ^ 2) (2 * Real.pi * x) x := by
        have hInner' : HasDerivAt (fun y : ℝ => Real.pi * y ^ 2)
            (Real.pi * (2 * x)) x := by
          have hraw := (hasDerivAt_const x Real.pi).mul ((hasDerivAt_id x).pow 2)
          have hfunc : ((fun _ : ℝ => Real.pi) * id ^ 2) =
              (fun y : ℝ => Real.pi * y ^ 2) := by
            funext y
            simp only [Pi.mul_apply, Pi.pow_apply, id_eq]
          rw [hfunc] at hraw
          have hval : 0 * ((id : ℝ → ℝ) ^ 2) x +
              Real.pi * ((2 : ℝ) * id x ^ (2 - 1) * 1) = Real.pi * (2 * x) := by
            norm_num [Pi.pow_apply]
          rw [← hval]
          exact hraw
        convert hInner' using 1; ring
      have hExp : HasDerivAt (fun y : ℝ => Real.exp (Real.pi * y ^ 2))
          (Real.exp (Real.pi * x ^ 2) * (2 * Real.pi * x)) x := by
        simpa using hInner.exp
      rw [deriv_fun_mul hP hExp.differentiableAt, hExp.deriv]
      calc
        deriv (aux_gaussianEstimate_polynomial n) x * Real.exp (Real.pi * x ^ 2) +
            aux_gaussianEstimate_polynomial n x *
              (Real.exp (Real.pi * x ^ 2) * (2 * Real.pi * x)) =
            (deriv (aux_gaussianEstimate_polynomial n) x +
                2 * Real.pi * x * aux_gaussianEstimate_polynomial n x) *
              Real.exp (Real.pi * x ^ 2) := by ring
        _ = aux_gaussianEstimate_polynomial (n + 1) x *
              Real.exp (Real.pi * x ^ 2) := by
          rw [aux_gaussianEstimate_polynomial_recurrence]
end Auto
