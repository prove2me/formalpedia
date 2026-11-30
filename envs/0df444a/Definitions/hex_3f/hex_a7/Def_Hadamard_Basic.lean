-- Prove2me | Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
-- name    : Hadamard_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T10:14:35.94913+00:00
-- url     : https://prove2.me/theorems/3fa7776b-f7a7-53da-807b-4dbfbfa41cf8
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Nicholas Bulka (nicholasbulka/li-criterion-rh-equivalence-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Li's criterion for the Riemann Hypothesis development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean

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
import Theorems.hex_a6.hex_43.Thm_LZCBorelCaratheodory_borel_caratheodory_point

set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
set_option linter.style.longFile 2900
namespace Hadamard
noncomputable def maxModulus (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  sSup {y : ℝ | ∃ z : ℂ, ‖z‖ = r ∧ y = ‖f z‖}
noncomputable def order (f : ℂ → ℂ) : ℝ :=
  Filter.limsup (fun r : ℝ =>
    if r > 0 ∧ maxModulus f r > 1 then
      Real.log (Real.log (maxModulus f r)) / Real.log r
    else 0) Filter.atTop
def hasFiniteOrder (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∃ (ρ₀ R₀ : ℝ), ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖f z‖ < Real.exp (‖z‖ ^ ρ₀)
noncomputable def weierstrass_E (p : ℕ) (w : ℂ) : ℂ :=
  (1 - w) * Complex.exp (∑ k ∈ Finset.range p, w^(k+1) / (k+1))
section CanonicalProduct
variable {d : ℕ} {zeros : ℕ → ℂ}
noncomputable def canonicalProductPartial (d : ℕ) (zeros : ℕ → ℂ)
    (s : Finset ℕ) (z : ℂ) : ℂ :=
  ∏ n ∈ s, weierstrass_E d (z / zeros n)
noncomputable def canonicalProduct (d : ℕ) (zeros : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∏' n, weierstrass_E d (z / zeros n)
end CanonicalProduct
alias borel_caratheodory_point := LZCBorelCaratheodory.borel_caratheodory_point
end Hadamard


