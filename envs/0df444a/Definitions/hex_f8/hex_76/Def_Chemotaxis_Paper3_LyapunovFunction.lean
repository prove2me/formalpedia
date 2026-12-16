-- Prove2me | Definitions.hex_f8.hex_76.Def_Chemotaxis_Paper3_LyapunovFunction
-- name    : Chemotaxis_Paper3_LyapunovFunction
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:24:51.267811+00:00
-- url     : https://prove2.me/theorems/f8769cfe-99ce-5082-b826-f4d6dc0c41d9
-- title:
--   Population entropy and signal energy on a bounded domain
-- statement:
--   For a bounded domain $\Omega$, the definitions introduce a scalar entropy integrand, its integral from the equilibrium population $u_*$, the resulting spatial entropy, a population dissipation moment, and a quadratic energy for the signal perturbation. The intended entropy regime is $u_*>0$ and $s>0$, with the density evaluated at positive population values. Writing $w=v-v_*$, the quantities are
--   $$
--   \begin{aligned}
--   g_m(\tau)&=1-(u_*/\tau)^{2m-1}, & h_m(s)&=\int_{u_*}^{s}g_m(\tau)\,d\tau, \\
--   F(t)&=\int_\Omega h_m(u(t,x))\,dx, & D_\theta[f]&=\int_\Omega(f-u_*)(f^\theta-u_*^\theta)\,dx, \\
--   E(t)&=\int_\Omega\bigl(\mu w(t,x)^2+|\nabla w(t,x)|^2\bigr)\,dx.
--   \end{aligned}
--   $$
--   The exponent $\theta$ may be taken to be the reaction exponent $\alpha$ to recover the corresponding population moment.
--
--   These definitions specify the population entropy, the moment used to express its production, and the signal energy used in Lyapunov functionals. They do not assert an evolution identity or a dissipation inequality.
-- source:
--   Chemotaxis/Paper3/LyapunovFunction.lean, lines 25-211, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_87.hex_11.Def_Chemotaxis_Paper3_PersistenceAndStabilityCriteria
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology
open Set
open scoped Interval
namespace Chemotaxis.Paper3
noncomputable section
/-- The scalar integrand in Paper3's entropy density
`h_m(s) = ∫_{u*}^{s} (1 - (u*/tau)^(2m-1)) d tau`. -/
def chemotaxisEntropyIntegrand (m uStar tau : ℝ) : ℝ :=
  1 - (uStar / tau) ^ (2 * m - 1)
/-- Paper3's entropy density for the nonminimal Lyapunov functional:
`h_m(s) = ∫_{u*}^{s} (1 - (u*/tau)^(2m-1)) d tau`.

The paper uses this on positive solution values.  The definition is total
because Lean functions are total, but the mathematically intended region is
`0 < uStar` and `0 < s`. -/
def chemotaxisEntropyDensity (m uStar s : ℝ) : ℝ :=
  ∫ tau in uStar..s, chemotaxisEntropyIntegrand m uStar tau
/-- The Paper3 entropy functional `F(t)=∫ h_m(u(t,x)) dx`, expressed through
the bounded-domain integral interface already used in Paper2/Paper3. -/
def chemotaxisEntropyFunctional
    (D : BoundedDomainData) (m uStar : ℝ)
    (u : ℝ → D.Point → ℝ) (t : ℝ) : ℝ :=
  D.integral fun x => chemotaxisEntropyDensity m uStar (u t x)
/-- The theta/entropy-production moment appearing in Paper3's stabilization
arguments.  With `theta = p.alpha`, this is the paper's
`∫ (u-u*) (u^alpha-(u*)^alpha)`. -/
def chemotaxisThetaDissipation
    (D : BoundedDomainData) (uStar theta : ℝ)
    (uSlice : D.Point → ℝ) : ℝ :=
  D.integral fun x => (uSlice x - uStar) * (uSlice x ^ theta - uStar ^ theta)
/-- Signal energy for the `w = v-v*` Lyapunov functional from the minimal-model
argument:
`∫ (mu w^2 + |∇w|^2)`.

The abstract domain API only exposes a gradient norm, not a vector gradient or
integration-by-parts theorem, so the actual PDE identity is kept as an explicit
hypothesis in the theorems below. -/
def chemotaxisSignalEnergy
    (D : BoundedDomainData) (mu vStar : ℝ)
    (v : ℝ → D.Point → ℝ) (t : ℝ) : ℝ :=
  D.integral fun x =>
    mu * (v t x - vStar) ^ 2 +
      (D.gradNorm (fun y => v t y - vStar) x) ^ 2
end
end Chemotaxis.Paper3
end


