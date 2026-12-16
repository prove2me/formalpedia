-- Prove2me | Definitions.hex_a9.hex_c1.Def_Chemotaxis_HigherDim_Existence_MaximalSolutionContinuation
-- name    : Chemotaxis_HigherDim_Existence_MaximalSolutionContinuation
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:03:34.578882+00:00
-- url     : https://prove2.me/theorems/a9c1efad-94a9-547d-bac8-250a31743d67
-- title:
--   Maximal Solutions and Finite-Time Loss of Positive Range Bounds
-- statement:
--   For $K=\overline{\Omega}$, the finite branch records a lifetime $T>0$ and a solution pair $(u,v)$ on $[0,T)$ with prescribed initial datum $u_0$ and parameters, relative to the domain normal given by the defining function. It requires one of the alternatives
--
--   $$
--   \begin{aligned}
--   &\bigl(\forall M\in\mathbb R\ \forall s\in[0,T)\ \exists t\in(s,T)\ \exists x\in K\quad M<u(t,x)\bigr)\\
--   &\quad\lor\ \bigl(\forall\delta>0\ \forall s\in[0,T)\ \exists t\in(s,T)\ \exists x\in K\quad u(t,x)<\delta\bigr).
--   \end{aligned}
--   $$
--
--   The second alternative does not itself assert positivity. A separate predicate requires that for every $\delta>0$ and every $M\in\mathbb R$ there exist $s\in[0,T)$ such that for every $t\in(s,T)$ it is not the case that $\delta\le u(t,x)\le M$ for all $x\in K$. For continuous slices the definitions also introduce $m(f)=\inf_{x\in K}f(x)$ and $\lVert f\rVert_\infty+m(f)^{-1}$, which for a positive slice is its maximum plus the reciprocal of its minimum.
--
--   The disjunction specifies the terminal behavior required of the finite branch. The separate predicate concerns every sufficiently late slice for each fixed band, while the scalar quantity measures the upper value and reciprocal lower value of an individual positive slice.
-- source:
--   Chemotaxis/HigherDim/Existence/MaximalSolutionContinuation.lean, lines 19-216, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_89.hex_de.Def_Chemotaxis_HigherDim_Existence_Base
import Definitions.hex_9c.hex_2d.Def_Chemotaxis_HigherDim_Solution
import Mathlib

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
/-- Arbitrarily large values occur arbitrarily close to the finite terminal time. -/
def UnboundedNear (Ω : Set (E n)) (T : ℝ) (u : ℝ → Scalar n) : Prop :=
  ∀ K : ℝ, ∀ s ∈ Ico 0 T,
    ∃ t ∈ Ioo s T, ∃ x ∈ closure Ω, K < u t x
/-- Values fall below every positive threshold arbitrarily close to the terminal time.
The predicate does not assert positivity; `IsSolution.pos` supplies it. -/
def ArbitrarilySmallNear (Ω : Set (E n)) (T : ℝ) (u : ℝ → Scalar n) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ s ∈ Ico 0 T,
    ∃ t ∈ Ioo s T, ∃ x ∈ closure Ω, u t x < δ
/-- The exact upper-blowup or lower-floor-loss alternative requested for IsSolution. -/
def EndpointAlternative (Ω : Set (E n)) (T : ℝ) (u : ℝ → Scalar n) : Prop :=
  UnboundedNear Ω T u ∨ ArbitrarilySmallNear Ω T u
/-- Every compact positive range band is eventually left by every terminal-time slice. -/
def EscapesPositiveBands (Ω : Set (E n)) (T : ℝ) (u : ℝ → Scalar n) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ s ∈ Ico 0 T,
    ∀ t ∈ Ioo s T, ¬ ∀ x ∈ closure Ω, δ ≤ u t x ∧ u t x ≤ M
/-- The infimum of a continuous slice on the closure. -/
def valueMin (Ω : Set (E n)) (f : KFun Ω) : ℝ :=
  sInf (Set.range (fun x : ↥(closure Ω) => f x))
/-- For a positive slice, this is maximum value plus reciprocal minimum value. -/
def escapeSize (Ω : Set (E n)) (f : KFun Ω) : ℝ :=
  ‖f‖ + (valueMin Ω f)⁻¹
/-- A maximal-continuation branch using the domain's actual defining normal. -/
inductive MaximalSolution (Ω : Set (E n)) (φ : Scalar n)
    (P : Parameters) (u₀ : Scalar n) : Type where
  /-- A finite positive lifetime together with its terminal-time alternative. -/
  | finite (Tmax : ℝ) (u v : ℝ → Scalar n)
      (Tmax_pos : 0 < Tmax)
      (solution : IsSolution Ω φ P Tmax u₀ u v)
      (alternative : EndpointAlternative Ω Tmax u)
  /-- One coherent pair that is a classical solution on every finite positive horizon. -/
  | global (u v : ℝ → Scalar n)
      (solution : ∀ T : ℝ, 0 < T → IsSolution Ω φ P T u₀ u v)
end Chemotaxis.HigherDim.Existence
end
end


