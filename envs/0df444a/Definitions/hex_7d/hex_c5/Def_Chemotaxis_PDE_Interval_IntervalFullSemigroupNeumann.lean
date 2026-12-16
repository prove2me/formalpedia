-- Prove2me | Definitions.hex_7d.hex_c5.Def_Chemotaxis_PDE_Interval_IntervalFullSemigroupNeumann
-- name    : Chemotaxis_PDE_Interval_IntervalFullSemigroupNeumann
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:00:17.897902+00:00
-- url     : https://prove2.me/theorems/7dc5759e-ef7a-5409-90be-847ab4ffcc27
-- title:
--   Reflection symmetry and homogeneous Neumann endpoint conditions
-- statement:
--   An auxiliary fact states that a real function invariant under $x\mapsto2c-x$ for every $x\in\mathbb R$ has derivative zero at $c$, with the derivative taken to be zero where the ordinary derivative does not exist. For all real $t,x,y$, the Neumann heat kernel satisfies
--   $$
--   K(t,-x,y)=K(t,x,y),\qquad K(t,x+2,y)=K(t,x,y),\qquad K(t,2-x,y)=K(t,x,y).
--   $$
--   For every real $t$ and every $f\colon\mathbb R\to\mathbb R$, the propagator is even about both $0$ and $1$. With the same derivative convention, it satisfies
--   $$
--   \partial_x[S(t)f](0)=\partial_x[S(t)f](1)=0.
--   $$
--
--   Reflection symmetry supplies the homogeneous Neumann endpoint identities without requiring a separate differentiability hypothesis for the stated derivative convention.
-- source:
--   Chemotaxis/PDE/Interval/IntervalFullSemigroupNeumann.lean, lines 42-147, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_7a.hex_e2.Def_Chemotaxis_PDE_Interval_IntervalNeumannFullKernel
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open MeasureTheory
open scoped Topology
namespace Chemotaxis
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
/-- **A function even about a point has zero derivative there.**  If
`f (2c − x) = f x` for all `x` (reflection symmetry about `c`), then
`deriv f c = 0`: differentiating both sides via the chain rule gives
`deriv f c = − deriv f c`. -/
theorem deriv_eq_zero_of_even_about {f : ℝ → ℝ} {c : ℝ}
    (hsymm : ∀ x : ℝ, f (2 * c - x) = f x) : deriv f c = 0 := by
  by_cases hdiff : DifferentiableAt ℝ f c
  · have h1 : HasDerivAt f (deriv f c) c := hdiff.hasDerivAt
    have hinner : HasDerivAt (fun x : ℝ => 2 * c - x) (-1 : ℝ) c := by
      have hsimpa := (hasDerivAt_const c (2 * c)).sub (hasDerivAt_id c)
      simp only [zero_sub] at hsimpa ⊢; exact hsimpa
    have h1' : HasDerivAt f (deriv f c) (2 * c - c) := by
      rw [show 2 * c - c = c by ring]; exact h1
    have hcomp : HasDerivAt (fun x : ℝ => f (2 * c - x)) (deriv f c * (-1)) c := by
      have hsimpa := h1'.comp c hinner
      simp only [mul_neg, mul_one] at hsimpa ⊢; exact hsimpa
    have hcomp' : HasDerivAt f (deriv f c * (-1)) c := by
      have hfun : (fun x : ℝ => f (2 * c - x)) = f := funext hsymm
      rwa [hfun] at hcomp
    have heq := h1.unique hcomp'
    have hd : deriv f c * (-1 : ℝ) = - deriv f c := by ring
    rw [hd] at heq
    linarith
  · exact deriv_zero_of_not_differentiableAt hdiff
/-- The full Neumann kernel is **even about `0`** in the spatial variable:
`K t (−x) y = K t x y`, by reindexing the period-`2` lattice `k ↦ −k` and the
evenness of the Gaussian. -/
theorem intervalNeumannFullKernel_even_zero (t x y : ℝ) :
    intervalNeumannFullKernel t (-x) y = intervalNeumannFullKernel t x y := by
  unfold intervalNeumannFullKernel
  rw [← (Equiv.neg ℤ).tsum_eq
    (fun k : ℤ => heatKernel t (x - y + 2 * k) + heatKernel t (x + y + 2 * k))]
  refine tsum_congr (fun k => ?_)
  have e1 : heatKernel t (-x - y + 2 * (k : ℝ))
      = heatKernel t (x + y + 2 * ((Equiv.neg ℤ k : ℤ) : ℝ)) := by
    rw [← heatKernel_neg t (x + y + 2 * ((Equiv.neg ℤ k : ℤ) : ℝ))]
    congr 1
    simp only [Equiv.neg_apply]
    push_cast; ring
  have e2 : heatKernel t (-x + y + 2 * (k : ℝ))
      = heatKernel t (x - y + 2 * ((Equiv.neg ℤ k : ℤ) : ℝ)) := by
    rw [← heatKernel_neg t (x - y + 2 * ((Equiv.neg ℤ k : ℤ) : ℝ))]
    congr 1
    simp only [Equiv.neg_apply]
    push_cast; ring
  rw [e1, e2, add_comm]
/-- The full Neumann kernel is **period `2`** in the spatial variable:
`K t (x + 2) y = K t x y`, by reindexing the lattice `k ↦ k + 1`. -/
theorem intervalNeumannFullKernel_period_two (t x y : ℝ) :
    intervalNeumannFullKernel t (x + 2) y = intervalNeumannFullKernel t x y := by
  unfold intervalNeumannFullKernel
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq
    (fun k : ℤ => heatKernel t (x - y + 2 * k) + heatKernel t (x + y + 2 * k))]
  refine tsum_congr (fun k => ?_)
  have e1 : heatKernel t (x + 2 - y + 2 * (k : ℝ))
      = heatKernel t (x - y + 2 * ((Equiv.addRight (1 : ℤ) k : ℤ) : ℝ)) := by
    congr 1
    simp only [Equiv.coe_addRight]
    push_cast; ring
  have e2 : heatKernel t (x + 2 + y + 2 * (k : ℝ))
      = heatKernel t (x + y + 2 * ((Equiv.addRight (1 : ℤ) k : ℤ) : ℝ)) := by
    congr 1
    simp only [Equiv.coe_addRight]
    push_cast; ring
  rw [e1, e2]
/-- The full Neumann kernel is **even about `1`**: `K t (2 − x) y = K t x y`,
combining period `2` with evenness about `0` (`2 − x = (−x) + 2`). -/
theorem intervalNeumannFullKernel_even_one (t x y : ℝ) :
    intervalNeumannFullKernel t (2 - x) y = intervalNeumannFullKernel t x y := by
  rw [show (2 - x : ℝ) = (-x) + 2 by ring,
    intervalNeumannFullKernel_period_two, intervalNeumannFullKernel_even_zero]
/-- The full Neumann semigroup is **even about `0`** in the spatial variable. -/
theorem intervalFullSemigroupOperator_even_zero (t : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    intervalFullSemigroupOperator t f (-x) = intervalFullSemigroupOperator t f x := by
  unfold intervalFullSemigroupOperator
  congr 1
  ext y
  rw [intervalNeumannFullKernel_even_zero]
/-- The full Neumann semigroup is **even about `1`** in the spatial variable. -/
theorem intervalFullSemigroupOperator_even_one (t : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    intervalFullSemigroupOperator t f (2 - x) = intervalFullSemigroupOperator t f x := by
  unfold intervalFullSemigroupOperator
  congr 1
  ext y
  rw [intervalNeumannFullKernel_even_one]
/-- **Left-endpoint Neumann for the full semigroup**: the spatial derivative of
`intervalFullSemigroupOperator t f` vanishes at `x = 0`. -/
theorem intervalFullSemigroupOperator_deriv_at_zero_eq_zero (t : ℝ) (f : ℝ → ℝ) :
    deriv (fun z : ℝ => intervalFullSemigroupOperator t f z) 0 = 0 := by
  refine deriv_eq_zero_of_even_about (c := 0) (fun x => ?_)
  rw [show (2 * (0 : ℝ) - x) = -x by ring]
  exact intervalFullSemigroupOperator_even_zero t f x
/-- **Right-endpoint Neumann for the full semigroup**: the spatial derivative of
`intervalFullSemigroupOperator t f` vanishes at `x = 1`. -/
theorem intervalFullSemigroupOperator_deriv_at_one_eq_zero (t : ℝ) (f : ℝ → ℝ) :
    deriv (fun z : ℝ => intervalFullSemigroupOperator t f z) 1 = 0 := by
  refine deriv_eq_zero_of_even_about (c := 1) (fun x => ?_)
  rw [show (2 * (1 : ℝ) - x) = 2 - x by ring]
  exact intervalFullSemigroupOperator_even_one t f x
end Chemotaxis
end


