-- Prove2me | Definitions.hex_f6.hex_57.Def_Chemotaxis_Paper2_IntervalBFormBNDuality
-- name    : Chemotaxis_Paper2_IntervalBFormBNDuality
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:34:03.881616+00:00
-- url     : https://prove2.me/theorems/f657eafc-d6f2-5e57-a23d-57ada1ba6331
-- title:
--   Neumann kernel symmetry and the conditional flux adjoint identity
-- statement:
--   Let $K_N$ be the full periodized Neumann heat kernel for $I=[0,1]$. For every $\tau>0$ and all real $x,y$,
--   $$
--   K_N(\tau,x,y)=K_N(\tau,y,x),\qquad
--   \partial_y K_N(\tau,x,y)=\left.\frac{d}{dz}K_N(\tau,z,x)\right|_{z=y}.
--   $$
--   For each $\tau>0$ and real-valued functions $g$ and $\psi$ on the real line, assume that $\partial_yK_N(\tau,x,y)g(y)\psi(x)$ is integrable for the product of Lebesgue measure restricted to $I$ with itself and that the spatial derivative of $S_N(\tau)\psi$ is represented by integration against the first spatial derivative of the kernel. Then the Neumann flux operator satisfies
--   $$
--   \int_I [B_N(\tau)g](x)\,\psi(x)\,dx=-\int_I g(y)\,\partial_y[S_N(\tau)\psi](y)\,dy.
--   $$
--
--   The symmetry identifies the derivative in the integration variable with the derivative in the output variable after exchanging the spatial arguments. The adjoint identity transfers the flux operator to the differentiated Neumann semigroup with a minus sign under the two stated analytic hypotheses.
-- source:
--   Chemotaxis/Paper2/IntervalBFormBNDuality.lean, lines 23-138, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_6a.hex_93.Def_Chemotaxis_Paper2_IntervalConjugateDuhamelMap
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open MeasureTheory
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalNeumannFullKernel intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
noncomputable section
namespace Chemotaxis.IntervalNeumannFullKernel
/-- Symmetry of the full periodised Neumann kernel. -/
theorem intervalNeumannFullKernel_symm {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    intervalNeumannFullKernel t x y = intervalNeumannFullKernel t y x := by
  unfold intervalNeumannFullKernel
  have hleft :
      (∑' k : ℤ, heatKernel t (x - y + 2 * (k : ℝ)))
        = ∑' k : ℤ, heatKernel t (y - x + 2 * (k : ℝ)) := by
    rw [← (Equiv.neg ℤ).tsum_eq
      (fun k : ℤ => heatKernel t (y - x + 2 * (k : ℝ)))]
    refine tsum_congr (fun k => ?_)
    rw [← heatKernel_neg t (y - x + 2 * ((Equiv.neg ℤ k : ℤ) : ℝ))]
    congr 1
    simp only [Equiv.neg_apply]
    push_cast
    ring
  have hright :
      (∑' k : ℤ, heatKernel t (x + y + 2 * (k : ℝ)))
        = ∑' k : ℤ, heatKernel t (y + x + 2 * (k : ℝ)) := by
    refine tsum_congr (fun k => ?_)
    congr 1
    ring
  rw [Summable.tsum_add, Summable.tsum_add, hleft, hright]
  · exact (latticeGaussianSummable ht (y - x))
  · exact (latticeGaussianSummable ht (y + x))
  · exact (latticeGaussianSummable ht (x - y))
  · exact (latticeGaussianSummable ht (x + y))
/-- The second-variable derivative of `K_N(t,x,y)` is the first-variable
derivative of the swapped kernel. -/
theorem deriv_intervalNeumannFullKernel_snd_eq_fst_swap
    {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    deriv (fun y' : ℝ => intervalNeumannFullKernel t x y') y
      = deriv (fun z : ℝ => intervalNeumannFullKernel t z x) y := by
  have hfun :
      (fun y' : ℝ => intervalNeumannFullKernel t x y')
        = fun z : ℝ => intervalNeumannFullKernel t z x := by
    funext z
    exact intervalNeumannFullKernel_symm ht x z
  rw [hfun]
end Chemotaxis.IntervalNeumannFullKernel
end
end

section
open Chemotaxis.PDE
open MeasureTheory
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalNeumannFullKernel intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
noncomputable section
namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart
open Chemotaxis.IntervalNeumannFullKernel
/-- Regular-function version of the B-form adjoint identity:

`∫ B_N(τ)g · ψ = -∫ g · ∂x(S_N(τ)ψ)`.

The two analytic hypotheses are exactly the Fubini product integrability and
the derivative-under-the-integral representation for `S_N(τ)ψ`. -/
theorem bN_duality_regular
    {τ : ℝ} (hτ : 0 < τ) (g ψ : ℝ → ℝ)
    (hF_int : Integrable
      (fun p : ℝ × ℝ =>
        deriv (fun y' : ℝ => intervalNeumannFullKernel τ p.1 y') p.2
          * g p.2 * ψ p.1)
      ((intervalMeasure 1).prod (intervalMeasure 1)))
    (hS_deriv : ∀ y : ℝ,
      deriv (fun z : ℝ => intervalFullSemigroupOperator τ ψ z) y
        =
      ∫ x,
        deriv (fun z : ℝ => intervalNeumannFullKernel τ z x) y * ψ x
        ∂ intervalMeasure 1) :
    (∫ x, intervalConjugateKernelOperator τ g x * ψ x ∂ intervalMeasure 1)
      =
    -(∫ y, g y *
        deriv (fun z : ℝ => intervalFullSemigroupOperator τ ψ z) y
        ∂ intervalMeasure 1) := by
  let μ := intervalMeasure 1
  have hinner :
      (fun x : ℝ =>
        intervalConjugateKernelOperator τ g x * ψ x)
        =
      fun x : ℝ =>
        -(∫ y,
          deriv (fun y' : ℝ => intervalNeumannFullKernel τ x y') y
            * g y * ψ x ∂ μ) := by
    funext x
    unfold intervalConjugateKernelOperator
    rw [neg_mul]
    congr 1
    rw [MeasureTheory.integral_mul_const]
  rw [hinner]
  rw [MeasureTheory.integral_neg]
  have hswap :
      (∫ x, ∫ y,
        deriv (fun y' : ℝ => intervalNeumannFullKernel τ x y') y
          * g y * ψ x ∂ μ ∂ μ)
        =
      ∫ y, ∫ x,
        deriv (fun y' : ℝ => intervalNeumannFullKernel τ x y') y
          * g y * ψ x ∂ μ ∂ μ := by
    simpa [μ, Function.uncurry] using
      (MeasureTheory.integral_integral_swap (μ := μ) (ν := μ)
        (f := fun x y : ℝ =>
          deriv (fun y' : ℝ => intervalNeumannFullKernel τ x y') y
            * g y * ψ x) hF_int)
  rw [hswap]
  congr 1
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    change (∫ x,
        deriv (fun y' : ℝ => intervalNeumannFullKernel τ x y') y
          * g y * ψ x ∂ μ)
      = g y * deriv (fun z : ℝ => intervalFullSemigroupOperator τ ψ z) y
    rw [hS_deriv y]
    rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change deriv (fun y' : ℝ => intervalNeumannFullKernel τ x y') y
          * g y * ψ x
        = g y * (deriv (fun z : ℝ => intervalNeumannFullKernel τ z x) y * ψ x)
      rw [deriv_intervalNeumannFullKernel_snd_eq_fst_swap hτ x y]
      ring
end Chemotaxis.Paper2.BFormPositiveDatumNegPart
end
end


