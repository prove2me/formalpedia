-- Prove2me | Definitions.hex_dc.hex_3b.Def_Chemotaxis_Paper3_IntervalDomainSectorial
-- name    : Chemotaxis_Paper3_IntervalDomainSectorial
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:50:26.325942+00:00
-- url     : https://prove2.me/theorems/dc3bf2e9-d614-5670-b40e-8f5f77153b4b
-- title:
--   Interval stability gauges and nonlinear orbit conditions
-- statement:
--   This collection defines the $C^1$ distance and an $X_p^\sigma$ gauge on the unit interval and groups them as stability gauges. The latter is the supremum distance for every choice of $\sigma$ and $p$. The definitions are
--   $$
--   d_{C^1}(f,g)=\|f-g\|_\infty+\|(f-g)'\|_\infty,\qquad d_{X_p^\sigma}(f,g)=\|f-g\|_\infty.
--   $$
--   It also formulates a small-data comparison of nonlinear classical orbits with the Neumann heat semigroup after removal of its constant mode, leaving the exponential decay of that semigroup separate. Two further conditions are retained for obstruction statements. One allows an equilibrium-dependent decay rate but still requires a uniform $C^1$ estimate at $t=0$ from supremum-small data. The other delays the estimate but does not require the target constants to form an equilibrium.
--
--   The gauges make the initial neighborhood a supremum-norm neighborhood. The eventual orbit condition for a positive logistic equilibrium starts after a uniform positive delay and imposes no mass constraint. Its linear comparison uses the full multipliers $e^{-d_k t}$, including the constant mode with $d_0=a\alpha$.
-- source:
--   Chemotaxis/Paper3/IntervalDomainSectorial.lean, lines 24-152, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_e1.hex_c3.Def_Chemotaxis_PDE_Interval_SpectralDecay
import Definitions.hex_8f.hex_23.Def_Chemotaxis_Paper3_EventualExponentialStability
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.PDE.SpectralDecay
noncomputable section
/-- Concrete `C¹` distance on the interval for the sectorial mainline. -/
def intervalDomainSectorialC1Distance
    (f g : intervalDomain.Point → ℝ) : ℝ :=
  intervalDomain.supNorm (fun x => f x - g x) +
    intervalDomain.supNorm
      (fun x => intervalDomain.gradNorm (fun y => f y - g y) x)
/-- Concrete `X^σ_p` gauge used by the sectorial interval bridge.

At this abstraction level it is the primitive sup-distance gauge; this makes
the `sup`-small to `X^σ_p`-small condition definitional for the concrete
mainline theorem. -/
def intervalDomainSectorialXpSigmaDistance
    (_sigma _pNorm : ℝ) (f g : intervalDomain.Point → ℝ) : ℝ :=
  intervalDomain.supNorm (fun x => f x - g x)
/-- Concrete stability norm package for the interval sectorial bridge. -/
def intervalDomainSectorialStabilityNorms :
    StabilityNorms intervalDomain where
  c1Distance := intervalDomainSectorialC1Distance
  xpSigmaDistance := intervalDomainSectorialXpSigmaDistance
@[simp] theorem intervalDomainSectorialStabilityNorms_c1Distance
    (f g : intervalDomain.Point → ℝ) :
    intervalDomainSectorialStabilityNorms.c1Distance f g =
      intervalDomainSectorialC1Distance f g := rfl
/-- The remaining nonlinear orbit-control input after the concrete
unit-interval analytic-semigroup spectral decay has been separated out.

This is deliberately weaker than assuming `SectorialLocalExponentialRaw`
directly: it asks for a Duhamel/small-data comparison of nonlinear classical
solutions to the concrete Neumann heat semigroup with the constant mode
removed.  The exponential time decay of that semigroup is proved in
`PDE/Interval/SpectralDecay.lean` and is applied below.

Point 17 status: conditional theorem frontier, state ③.  The spectral-decay
subblock is discharged by `unitIntervalNeumannHeatSemigroupP0Compl_opNorm_le`;
the remaining named frontier is the nonlinear orbit comparison encoded here. -/
def IntervalDomainSpectralSemigroupOrbitBoundRaw
    (p : CM2Params) (N : StabilityNorms intervalDomain) : Prop :=
  ∀ sigma pNorm uStar vStar,
    1 / 2 < sigma → sigma < 1 → 1 < pNorm →
    LinearlyStable unitIntervalNeumannSpectrum p uStar vStar →
      ∃ eps > 0, ∃ C > 0,
        ∀ u₀ : intervalDomain.Point → ℝ, PositiveInitialDatum intervalDomain u₀ →
          N.xpSigmaDistance sigma pNorm u₀ (fun _ => uStar) ≤ eps →
            ∀ u v : ℝ → intervalDomain.Point → ℝ,
              IsPaper2GlobalClassicalSolution intervalDomain p u v →
              InitialTrace intervalDomain u₀ u →
                ∀ t, (ht : 0 ≤ t) →
                  N.c1Distance (u t) (fun _ => uStar) +
                    N.c1Distance (v t) (fun _ => vStar) ≤
                      C * ‖unitIntervalNeumannHeatSemigroupP0Compl t ht‖
/-- The rejected all-time existential-rate repair, retained so the formal
zero-time obstruction remains stated against the exact false proposition.

Allowing the rate to depend on the stable equilibrium fixes the mean-mode
rate mismatch, but this version still asks for a uniform `C¹` estimate at
`t = 0` from rough initial data. -/
def IntervalDomainSpectralSemigroupOrbitBoundAllTimeExistentialRate
    (p : CM2Params) (N : StabilityNorms intervalDomain) : Prop :=
  ∀ sigma pNorm uStar vStar,
    1 / 2 < sigma → sigma < 1 → 1 < pNorm →
    LinearlyStable unitIntervalNeumannSpectrum p uStar vStar →
      ∃ eps > 0, ∃ C > 0, ∃ rate > 0,
        ∀ u₀ : intervalDomain.Point → ℝ, PositiveInitialDatum intervalDomain u₀ →
          N.xpSigmaDistance sigma pNorm u₀ (fun _ => uStar) ≤ eps →
            ∀ u v : ℝ → intervalDomain.Point → ℝ,
              IsPaper2GlobalClassicalSolution intervalDomain p u v →
              InitialTrace intervalDomain u₀ u →
                ∀ t, 0 ≤ t →
                  N.c1Distance (u t) (fun _ => uStar) +
                    N.c1Distance (v t) (fun _ => vStar) ≤
                      C * Real.exp (-rate * t)
/-- The eventual-time frontier before requiring the target constants to be an
actual steady state.  It is retained solely to state the corresponding
formal obstruction: spectral stability of nonzero modes alone does not imply
convergence to arbitrary constants. -/
def IntervalDomainSpectralSemigroupOrbitBoundEventualWithoutEquilibrium
    (p : CM2Params) (N : StabilityNorms intervalDomain) : Prop :=
  ∀ sigma pNorm uStar vStar,
    1 / 2 < sigma → sigma < 1 → 1 < pNorm →
    LinearlyStable unitIntervalNeumannSpectrum p uStar vStar →
      ∃ eps > 0, ∃ C > 0, ∃ rate > 0, ∃ t₀ > 0,
        ∀ u₀ : intervalDomain.Point → ℝ, PositiveInitialDatum intervalDomain u₀ →
          N.xpSigmaDistance sigma pNorm u₀ (fun _ => uStar) ≤ eps →
            ∀ u v : ℝ → intervalDomain.Point → ℝ,
              IsPaper2GlobalClassicalSolution intervalDomain p u v →
              InitialTrace intervalDomain u₀ u →
                ∀ t, t₀ ≤ t →
                  N.c1Distance (u t) (fun _ => uStar) +
                    N.c1Distance (v t) (fun _ => vStar) ≤
                      C * Real.exp (-rate * t)
/-- The valid Stage-B orbit frontier for a positive logistic equilibrium.

The input neighborhood is the physical sup norm, the estimate begins only
after a uniform positive delay, and no mass constraint is imposed.  The proof
uses `unitIntervalFullLinearizedSemigroupCoeff`, whose multiplier is the full
`exp (-d_k t)` for every mode, including `d_0 = a*alpha`; the projected pure
heat semigroup in the old raw frontier is not part of this interface.

The explicit `p.m = 1` condition records that the legacy `intervalDomain`
model has flux `u`, while the general-`m` paper linearization belongs to
`intervalDomainM`. -/
def IntervalDomainSpectralSemigroupOrbitBoundEventualEquilibriumWithoutMass
    (p : CM2Params) (N : StabilityNorms intervalDomain) : Prop :=
  p.m = 1 ∧
  ∀ uStar vStar,
    0 < p.a →
    Paper3ConstantEquilibrium p uStar vStar →
    LinearlyStable unitIntervalNeumannSpectrum p uStar vStar →
      ∃ delta > 0, ∃ C > 0, ∃ rate > 0, ∃ t₀ > 0,
        ∀ u₀ : intervalDomain.Point → ℝ, PositiveInitialDatum intervalDomain u₀ →
          SupCloseToConstant intervalDomain u₀ uStar delta →
            ∀ u v : ℝ → intervalDomain.Point → ℝ,
              IsPaper2GlobalClassicalSolution intervalDomain p u v →
              InitialTrace intervalDomain u₀ u →
                ∀ t, t₀ ≤ t →
                  N.c1Distance (u t) (fun _ => uStar) +
                    N.c1Distance (v t) (fun _ => vStar) ≤
                      C * Real.exp (-rate * t)
end
end Chemotaxis.Paper3
end


