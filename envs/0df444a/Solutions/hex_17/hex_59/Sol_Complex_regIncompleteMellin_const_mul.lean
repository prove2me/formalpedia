-- Prove2me | solution 1 for Complex.regIncompleteMellin_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:36:20.566525+00:00
-- url     : https://prove2.me/submissions/06bf63a9-7969-4fe6-8a10-27e867238760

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
theorem _root_.solution {α : ℂ} {a : ℝ} {K : ℝ → ℂ} (c : ℂ) :
    regIncompleteMellin α a (fun t => c * K t) = c * regIncompleteMellin α a K := by
  unfold regIncompleteMellin
  have hfun : (fun t : ℝ => (t : ℂ) ^ (α - 1) * (c * K t)) =
      fun t : ℝ => c * ((t : ℂ) ^ (α - 1) * K t) := by
    funext t; ring
  rw [hfun, MeasureTheory.integral_const_mul, mul_left_comm]
end Complex
