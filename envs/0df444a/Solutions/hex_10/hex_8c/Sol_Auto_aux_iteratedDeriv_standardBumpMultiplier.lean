-- Prove2me | solution 1 for Auto.aux_iteratedDeriv_standardBumpMultiplier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:20:32.90372+00:00
-- url     : https://prove2.me/submissions/c7ea7936-7d71-4f95-9f63-fb6bfa33c696

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_db.hex_63.Thm_Auto_aux_iteratedDeriv_complexOfReal_pow

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (m q : ℕ) (x : ℝ) :
    iteratedDeriv q
      (fun t : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ m) x =
      (2 * (Real.pi : ℂ) * Complex.I) ^ m *
        (m.descFactorial q : ℂ) * (x : ℂ) ^ (m - q) := by
  have hfactor : (fun t : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ m) =
      fun t : ℝ => (2 * (Real.pi : ℂ) * Complex.I) ^ m * (t : ℂ) ^ m := by
    funext t
    rw [mul_pow]
  rw [hfactor]
  have hcont : ContDiffAt ℝ (q : ℕ∞) (fun t : ℝ => (t : ℂ) ^ m) x := by
    have h : ContDiff ℝ (q : ℕ∞) (fun t : ℝ => (Complex.ofRealCLM t) ^ m) :=
      (Complex.ofRealCLM.contDiff).pow m
    exact h.contDiffAt
  rw [iteratedDeriv_const_mul _ hcont]
  rw [aux_iteratedDeriv_complexOfReal_pow]
  ring
end Auto
