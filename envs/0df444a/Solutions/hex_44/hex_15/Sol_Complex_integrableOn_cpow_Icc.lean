-- Prove2me | solution 1 for Complex.integrableOn_cpow_Icc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:39.173073+00:00
-- url     : https://prove2.me/submissions/a64e8035-d8cc-494a-82ab-5cfe0f07a27e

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
theorem _root_.solution {α : ℂ} {a : ℝ} (hα : 0 < α.re) (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (α - 1)) (Icc 0 a) := by
  rcases eq_or_lt_of_le ha with rfl | _
  · simp
  have h : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (α - 1)) volume 0 a :=
    intervalIntegral.intervalIntegrable_cpow' (by simpa [sub_re] using hα)
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le ha).1 h
end Complex
