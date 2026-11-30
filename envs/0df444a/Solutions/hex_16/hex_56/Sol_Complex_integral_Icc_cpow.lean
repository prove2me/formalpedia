-- Prove2me | solution 1 for Complex.integral_Icc_cpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:05:59.17411+00:00
-- url     : https://prove2.me/submissions/ab2f0ad4-1364-44f2-8a46-69075d31cdf4

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_43.hex_cd.Def_Pochhammer_IncompleteMellin

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Set Filter intervalIntegral
open scoped Topology
public section
noncomputable section
open Complex
namespace Complex
theorem _root_.solution {β : ℂ} {a : ℝ} (hβ : 0 < β.re) (ha : 0 < a) :
    (∫ t in Icc (0 : ℝ) a, (t : ℂ) ^ (β - 1)) = (a : ℂ) ^ β / β := by
  have hI := _root_.integral_cpow (a := (0 : ℝ)) (b := a) (r := β - 1)
    (Or.inl (by simpa [sub_re] using hβ))
  have hne : β ≠ 0 := ne_zero_of_re_pos hβ
  rw [intervalIntegral.integral_of_le ha.le] at hI
  rw [integral_Icc_eq_integral_Ioc, hI]
  simp [sub_add_cancel, zero_cpow hne]
end Complex
