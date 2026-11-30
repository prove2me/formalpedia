-- Prove2me | solution 1 for Auto.aux_iteratedDeriv_fourierPhase_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:55:20.804123+00:00
-- url     : https://prove2.me/submissions/470797aa-7b66-4d1a-bf43-a07b5cf3b964

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_b0.hex_c4.Thm_Auto_aux_fourierPhase_contDiff
public import Theorems.hex_b3.hex_c3.Thm_Auto_aux_iteratedDeriv_fourierPhase

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) (y t : ℝ) :
    iteratedDeriv n (fun u : ℝ => (Real.fourierChar (u * y)).1 - 1) t =
      if n = 0 then (Real.fourierChar (t * y)).1 - 1 else
        (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) ^ n *
          (Real.fourierChar (t * y)).1 := by
  cases n with
  | zero => simp
  | succ n =>
      change iteratedDeriv (n + 1)
        ((fun u : ℝ => (Real.fourierChar (u * y)).1) - fun _ => (1 : ℂ)) t = _
      have hphase : ContDiffAt ℝ (n + 1)
          (fun u : ℝ => (Real.fourierChar (u * y)).1) t :=
        (aux_fourierPhase_contDiff (n + 1) y).contDiffAt
      have hconst : ContDiffAt ℝ (n + 1) (fun _ : ℝ => (1 : ℂ)) t :=
        contDiff_const.contDiffAt
      rw [iteratedDeriv_sub hphase hconst, iteratedDeriv_const,
        if_neg (Nat.succ_ne_zero _)]
      rw [aux_iteratedDeriv_fourierPhase]
      simp
end Auto
