-- Prove2me | solution 1 for Complex.regIncompleteMellin_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:15:02.974504+00:00
-- url     : https://prove2.me/submissions/337486cb-3ec3-4cce-9534-0f757523bde4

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
public import Theorems.hex_ea.hex_66.Thm_Complex_integrableOn_cpow_mul_Icc

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Set Filter intervalIntegral
open scoped Topology
public section
noncomputable section
open Complex
namespace Complex
theorem _root_.solution {α : ℂ} {a : ℝ} (hα : 0 < α.re) (ha : 0 ≤ a)
    {K L : ℝ → ℂ} (hK : ContinuousOn K (Icc 0 a)) (hL : ContinuousOn L (Icc 0 a)) :
    regIncompleteMellin α a (fun t => K t + L t) =
      regIncompleteMellin α a K + regIncompleteMellin α a L := by
  unfold regIncompleteMellin
  have hKL : ContinuousOn (fun t => K t + L t) (Icc 0 a) := hK.add hL
  have hintK := integrableOn_cpow_mul_Icc hα ha hK
  have hintL := integrableOn_cpow_mul_Icc hα ha hL
  have hadd :
      (∫ t in Icc (0 : ℝ) a, (t : ℂ) ^ (α - 1) * (K t + L t)) =
        (∫ t in Icc (0 : ℝ) a, (t : ℂ) ^ (α - 1) * K t) +
          ∫ t in Icc (0 : ℝ) a, (t : ℂ) ^ (α - 1) * L t := by
    simp_rw [mul_add]
    exact integral_add hintK hintL
  rw [hadd, mul_add]
end Complex
