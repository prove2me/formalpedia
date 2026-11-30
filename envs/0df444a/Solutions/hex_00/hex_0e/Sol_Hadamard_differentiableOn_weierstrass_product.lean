-- Prove2me | solution 1 for Hadamard.differentiableOn_weierstrass_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:11:58.473646+00:00
-- url     : https://prove2.me/submissions/96979927-5cb8-498a-b382-63c09ebfbfdc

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
import Theorems.hex_a6.hex_aa.Thm_Hadamard_weierstrass_E_differentiable
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_b6.hex_d1.Thm_Hadamard_weierstrass_product_hasProdLocallyUniformlyOn
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero

set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
set_option linter.style.longFile 2900
open Hadamard
namespace Hadamard
theorem _root_.solution
    (a : ℕ → ℂ) (p : ℕ → ℕ) (u : ℕ → ℝ)
    (hu : Summable u)
    (h : ∀ᶠ n in atTop, ∀ z : ℂ, ‖(weierstrass_E (p n) (z / a n) - 1 : ℂ)‖ ≤ u n) :
    DifferentiableOn ℂ (fun z : ℂ => ∏' n, weierstrass_E (p n) (z / a n)) (Set.univ : Set ℂ) := by
  classical
  -- Get local uniform convergence of the partial products.
  have hprod := weierstrass_product_hasProdLocallyUniformlyOn (a := a) (p := p) (u := u) hu h
  have hseq :
      TendstoLocallyUniformlyOn
        (fun N z ↦ ∏ i ∈ Finset.range N, weierstrass_E (p i) (z / a i))
        (fun z ↦ ∏' n, weierstrass_E (p n) (z / a n))
        atTop (Set.univ : Set ℂ) :=
    hprod.tendstoLocallyUniformlyOn_finsetRange
  -- Each partial product is entire (finite product of entire functions).
  have hdiff :
      ∀ᶠ N in (atTop : Filter ℕ),
        DifferentiableOn ℂ
          (fun z ↦ ∏ i ∈ Finset.range N, weierstrass_E (p i) (z / a i))
          (Set.univ : Set ℂ) := by
    refine Filter.Eventually.of_forall ?_
    intro N
    have hfun :
        DifferentiableOn ℂ
          (∏ i ∈ Finset.range N, (fun z : ℂ => weierstrass_E (p i) (z / a i)))
          (Set.univ : Set ℂ) := by
      refine DifferentiableOn.finsetProd (𝕜 := ℂ) (𝔸' := ℂ) ?_
      intro i hi
      have hE : Differentiable ℂ (weierstrass_E (p i)) := weierstrass_E_differentiable (p i)
      have hdiv : Differentiable ℂ (fun z : ℂ => z / a i) := by fun_prop
      exact (hE.comp hdiv).differentiableOn
    simpa [Finset.prod_fn] using hfun
  -- A locally uniform limit of holomorphic functions is holomorphic.
  simpa using hseq.differentiableOn hdiff isOpen_univ
end Hadamard
