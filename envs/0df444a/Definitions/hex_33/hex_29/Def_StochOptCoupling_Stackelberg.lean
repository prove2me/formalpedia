-- Prove2me | Definitions.hex_33.hex_29.Def_StochOptCoupling_Stackelberg
-- name    : StochOptCoupling_Stackelberg
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:20.145394+00:00
-- url     : https://prove2.me/theorems/3329902d-4958-537b-9f14-6ef6bdd24d77
-- title:
--   Section 5.1: Stackelberg principals: the linear leader objective, leader-optimal equilibria, w⋆_B, P⋆_B and the modified objective
-- statement:
--   Let $C$ be a test cone on the compact Polish space $X$, $f$ the follower's bounded upper semicontinuous objective, $M\subseteq\Delta(X)$ the leader's feasible set, and $w_A,w_B:X\to\mathbb R$.
--
--   - The **leader's linear objective** is $W(\mu,\nu)=\int w_A\,d\mu+\int w_B\,d\nu$.
--   - A **leader-optimal equilibrium** is a pair $(\mu,\nu)\in G^M_f$ that maximizes $W$ over $G^M_f$. The follower best-responds and breaks ties in the leader's favour.
--   - $w^\star_B(x)=\max\{\int w_B\,d\eta:\eta\in X^\star_f(\delta_x)\}$ (written as a supremum), and $P^\star_B(x)$ is the set of maximizers.
--   - The **modified objective** is $\mu\mapsto\int(w_A+w^\star_B)\,d\mu$.
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Section 5.1, p. 42 (PDF 42)

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_eb.hex_bc.Def_StochOptCoupling_TestCone
import Definitions.hex_68.hex_62.Def_StochOptCoupling_StochOpt

open MeasureTheory

namespace StochOptCoupling

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The leader's linear objective (Section 5.1, p. 42):
`W(μ, ν) = ∫ w_A dμ + ∫ w_B dν`. -/
noncomputable def linearLeaderObjective (wA wB : X → ℝ)
    (p : ProbabilityMeasure X × ProbabilityMeasure X) : ℝ :=
  ∫ x, wA x ∂(p.1 : Measure X) + ∫ x, wB x ∂(p.2 : Measure X)

/-- A leader-optimal equilibrium (p. 42): `(μ, ν) ∈ G^M_f` maximizing `W` over `G^M_f` (the follower
best-responds with `ν ∈ X⋆_f(μ)` and breaks ties in the leader's favour). -/
def IsLeaderOptimal (C : Set (X → ℝ)) (f : X → ℝ) (M : Set (ProbabilityMeasure X))
    (W : ProbabilityMeasure X × ProbabilityMeasure X → ℝ)
    (p : ProbabilityMeasure X × ProbabilityMeasure X) : Prop :=
  IsNestedSolution C f M W p

/-- `w⋆_B(x) = max_{η ∈ X⋆_f(δ_x)} ∫ w_B dη` (p. 42), written as a supremum. -/
noncomputable def wStarB (C : Set (X → ℝ)) (f wB : X → ℝ) (x : X) : ℝ :=
  sSup ((fun η : ProbabilityMeasure X => ∫ y, wB y ∂(η : Measure X)) '' solSet C f (diracPM x))

/-- `P⋆_B(x) = argmax_{η ∈ X⋆_f(δ_x)} ∫ w_B dη` (p. 42). -/
def PStarB (C : Set (X → ℝ)) (f wB : X → ℝ) (x : X) : Set (ProbabilityMeasure X) :=
  {η | η ∈ solSet C f (diracPM x) ∧ ∀ η' ∈ solSet C f (diracPM x),
    ∫ y, wB y ∂(η' : Measure X) ≤ ∫ y, wB y ∂(η : Measure X)}

/-- The modified objective (p. 42): `μ ↦ ∫ (w_A(x) + w⋆_B(x)) μ(dx)`. -/
noncomputable def modifiedObjective (C : Set (X → ℝ)) (f wA wB : X → ℝ)
    (μ : ProbabilityMeasure X) : ℝ :=
  ∫ x, (wA x + wStarB C f wB x) ∂(μ : Measure X)

end StochOptCoupling


