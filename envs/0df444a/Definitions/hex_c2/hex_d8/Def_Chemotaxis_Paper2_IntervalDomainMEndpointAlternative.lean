-- Prove2me | Definitions.hex_c2.hex_d8.Def_Chemotaxis_Paper2_IntervalDomainMEndpointAlternative
-- name    : Chemotaxis_Paper2_IntervalDomainMEndpointAlternative
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:03:32.104979+00:00
-- url     : https://prove2.me/theorems/c2d82b7a-7b4d-5aab-844e-5abc6e7e6663
-- title:
--   Upper growth and loss of the positive lower bound near a finite horizon
-- statement:
--   For a bounded spatial domain with interior $\Omega$ and finite horizon $T$, define an endpoint alternative by the following disjunction.
--   $$
--   \begin{gathered}
--   \bigl[\forall M\in\mathbb R\ \forall S\in(0,T)\ \exists t\in(S,T)\ \exists x\in\Omega\ \ u(t,x)>M\bigr]\\
--   \lor\\
--   \bigl[\forall\delta>0\ \forall S\in(0,T)\ \exists t\in(S,T)\ \exists x\in\Omega\ \ u(t,x)<\delta\bigr].
--   \end{gathered}
--   $$
--   The first property describes arbitrarily large population values and the second describes failure of a uniform positive lower bound, in each case using only interior spatial points.
--
--   The disjunction formulates the two possible endpoint behaviors in terms of witnesses in every nonempty time tail, rather than witnesses somewhere in the full lifetime.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMEndpointAlternative.lean, lines 21-40, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c0.hex_51.Def_Chemotaxis_Paper2_BoundedDomainDefinitions
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Set Topology
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMContinuation
/-- Arbitrarily large population values occur in every nonempty time tail
before the finite horizon. -/
def UpperEndpointTail
    (D : BoundedDomainData) (T : ℝ) (u : ℝ → D.Point → ℝ) : Prop :=
  ∀ M S, 0 < S → S < T →
    ∃ t x, S < t ∧ t < T ∧ x ∈ D.inside ∧ M < u t x
/-- Arbitrarily small positive-population values occur in every nonempty time
tail before the finite horizon. -/
def FloorEndpointTail
    (D : BoundedDomainData) (T : ℝ) (u : ℝ → D.Point → ℝ) : Prop :=
  ∀ δ > 0, ∀ S, 0 < S → S < T →
    ∃ t x, S < t ∧ t < T ∧ x ∈ D.inside ∧ u t x < δ
/-- Paper-faithful finite-horizon alternative: the loss of extendibility is
witnessed arbitrarily close to the endpoint, rather than merely somewhere in
the whole lifetime. -/
def EndpointFiniteHorizonAlternative
    (D : BoundedDomainData) (T : ℝ) (u : ℝ → D.Point → ℝ) : Prop :=
  UpperEndpointTail D T u ∨ FloorEndpointTail D T u
end Chemotaxis.Paper2.IntervalDomainMContinuation
end
end


