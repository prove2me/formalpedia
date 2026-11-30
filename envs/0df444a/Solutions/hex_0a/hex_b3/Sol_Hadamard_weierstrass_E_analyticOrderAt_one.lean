-- Prove2me | solution 1 for Hadamard.weierstrass_E_analyticOrderAt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:25:38.714149+00:00
-- url     : https://prove2.me/submissions/d65e0e2a-266f-4673-ad34-2e6485690798

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Algebra.Polynomial.Degree.Defs
import Definitions.hex_31.hex_26.Def_FunctionsOfOneComplexVariable_EntireLog
import Definitions.hex_63.hex_d9.Def_FunctionsOfOneComplexVariable_BorelCaratheodory
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Theorems.hex_a0.hex_eb.Thm_Hadamard_weierstrass_E_at_one
import Theorems.hex_a6.hex_aa.Thm_Hadamard_weierstrass_E_differentiable
import Theorems.hex_ea.hex_08.Thm_Hadamard_deriv_weierstrass_E_at_one_ne_zero

set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
set_option linter.style.longFile 2900
open Hadamard
namespace Hadamard
theorem _root_.solution (p : ℕ) :
    analyticOrderAt (weierstrass_E p) (1 : ℂ) = 1 := by
  have hanalytic : AnalyticAt ℂ (weierstrass_E p) (1 : ℂ) :=
    (weierstrass_E_differentiable p).analyticAt 1
  have hzero : weierstrass_E p (1 : ℂ) = 0 := weierstrass_E_at_one p
  have hderiv : deriv (weierstrass_E p) (1 : ℂ) ≠ 0 :=
    deriv_weierstrass_E_at_one_ne_zero p
  have h := hanalytic.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hderiv
  simp only [hzero, sub_zero] at h
  exact h
end Hadamard
