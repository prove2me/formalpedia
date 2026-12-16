-- Prove2me | Definitions.hex_24.hex_51.Def_Chemotaxis_Paper3_IntervalDomainMPositiveHeatShiftSeed
-- name    : Chemotaxis_Paper3_IntervalDomainMPositiveHeatShiftSeed
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:11:37.155584+00:00
-- url     : https://prove2.me/theorems/2451922c-7acd-52fd-b5d4-1f851ab51594
-- title:
--   Half square-root seeds for a strictly positive Neumann heat shift
-- statement:
--   Let $I=[0,1]$ and let $w$ be a real-valued slice on $I$. Write $\widetilde w$ for its extension by zero outside $I$. The half square-root seed is the function $f(y)=\tfrac12\sqrt{w(\max\{0,\min\{y,1\}\})}$ on $\mathbb R$. For real parameters $M$ and $\delta_{\max}$, the seed data require a real $\delta$ with $0<\delta<\delta_{\max}$, then a real bound $K$ and a real-valued function $f$ on $\mathbb R$ equal to the half square-root seed. The function $f$ must be continuous on $\mathbb R$ and hence on $I$, nonnegative on $I$, and strictly positive at some point of $I$. It must satisfy $f(y)^2\le\widetilde w(y)$ for every $y\in I$. Its normalized Neumann cosine coefficients are $a_0=\int_0^1 f(y)\,dy$ and $a_n=2\int_0^1 f(y)\cos(n\pi y)\,dy$ for $n\ge1$. They must satisfy $|a_n|\le K$ for every $n\ge0$ and $\sum_{n=0}^{\infty}a_n^2<\infty$. The final requirement is
--   $$
--   e^{-M\delta}\bigl(S_N(\delta)f(x)\bigr)^2\le\widetilde w(x)\qquad\text{for every }x\in[0,1].
--   $$
--   Here $S_N(t)$ is the heat propagator with homogeneous Neumann boundary conditions at $0$ and $1$. For $t>0$ it integrates against the full period-two image kernel $\sum_{k\in\mathbb Z}\bigl[G_t(x-y+2k)+G_t(x+y+2k)\bigr]$ over $y\in I$ with respect to Lebesgue measure, where $G_t(z)=(4\pi t)^{-1/2}e^{-z^2/(4t)}$.
--
--   These definitions specify the seed and spectral conditions for using the squared Neumann heat profile as a lower barrier beneath the slice at one strictly positive heat time below the prescribed upper bound.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMPositiveHeatShiftSeed.lean, lines 21-72, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_dc.hex_7c.Def_Chemotaxis_Paper2_IntervalChiNegTruncatedRestartStrictPos
import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter Topology Set
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalMildPicardThreshold (unitClip unitClip_of_mem)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
noncomputable section
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2.BFormPositiveDatumNegPart
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- A half-sized square-root seed leaves room for replacing the repository's
zero-time semigroup convention by a small strictly positive heat time. -/
def halfRestartSliceSqrtSeed
    (w : intervalDomainPoint → ℝ) : ℝ → ℝ :=
  fun y => restartSliceSqrtSeed w y / 2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Spectral and positive-heat-time data attached to one strictly positive
continuous interval slice. -/
def PositiveHeatShiftSliceSeedData
    (w : intervalDomainPoint → ℝ) (M : ℝ) (δmax : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < δmax ∧
    ∃ K : ℝ, ∃ f : ℝ → ℝ,
      f = halfRestartSliceSqrtSeed w ∧
      Continuous f ∧
      SquareHeatSeed (intervalDomainLift w) f ∧
      (∀ n, |cosineCoeffs f n| ≤ K) ∧
      Summable (fun n : ℕ => (cosineCoeffs f n) ^ 2) ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        squareHeatBarrier M f δ x ≤ intervalDomainLift w x
end Chemotaxis.Paper3
end
end


