-- Prove2me | Definitions.hex_7a.hex_ba.Def_ParamSDPTraj_IsNonDifferentiablePoint
-- name    : ParamSDPTraj_IsNonDifferentiablePoint
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-10-31T03:14:59.170427+00:00
-- url     : https://prove2.me/theorems/7abae5e2-0322-4229-84aa-869506bb3459
-- title:
--   Non-differentiable point
-- statement:
--   A pair $(X^*,t^*)$ is a **non-differentiable point** of $F$ if $F(t^*)=\{X^*\}$ and there is $\varepsilon>0$ such that:
--
--   1. $F$ is single-valued and continuous at every $t\in(t^*-\varepsilon,t^*+\varepsilon)$;
--   2. $F$ is not differentiable at $t^*$.
--
--   **Formalization Note** The interval lies in $T$.
-- source:
--   Bellon, Henrion, Kungurtsev, Mareček, Parametric Semidefinite Programming: Geometry of the Trajectory of Solutions, arXiv:2104.05445v3, Definition 3.6, p.13

import Mathlib
import Definitions.hex_a3.hex_54.Def_ParamSDPTraj_SingleValuedAt
import Definitions.hex_7f.hex_a5.Def_ParamSDPTraj_PKContinuousAt
import Definitions.hex_46.hex_d1.Def_ParamSDPTraj_MapDifferentiableAt

namespace ParamSDPTraj

/-- **Non-differentiable point.**
Bellon, Henrion, Kungurtsev, Mareček, *Parametric Semidefinite Programming: Geometry of the
Trajectory of Solutions*, arXiv:2104.05445v3, Definition 3.6, p.13: "At a non-differentiable point (X∗, t∗), P∗(t∗) = {X∗} and there
exists ε > 0 such that • P∗(t) is single-valued and continuous for every t ∈ (t∗ − ε, t∗ + ε),
• P∗(t) is not differentiable at t∗."

**Formalization Note** The interval lies in `T`, as in `IsRegularPoint`. -/
def IsNonDifferentiablePoint {n : ℕ} (T : Set ℝ) (F : ℝ → Set (Matrix (Fin n) (Fin n) ℝ)) (X : Matrix (Fin n) (Fin n) ℝ) (tstar : ℝ) :
    Prop :=
  F tstar = {X} ∧ ∃ ε > 0, Set.Ioo (tstar - ε) (tstar + ε) ⊆ T ∧
    (∀ t ∈ Set.Ioo (tstar - ε) (tstar + ε), SingleValuedAt F t ∧ PKContinuousAt T F t) ∧
    ¬ MapDifferentiableAt F tstar

end ParamSDPTraj


