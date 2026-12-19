-- Prove2me | Definitions.hex_2e.hex_9d.Def_PriorAgnosticAgg_normInst
-- name    : PriorAgnosticAgg_normInst
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T12:55:18.131489+00:00
-- url     : https://prove2.me/theorems/2e9db2c2-8f1d-5bd6-a788-b3bcb195ade8
-- title:
--   Normalized instance $(\Theta^\dagger,\pi^\dagger)$ on the state space $\{0,1\}$
-- statement:
--   Given an instance $(\Theta,\pi)$ with state space $\Theta=\{\theta_1\le\theta_2\}$, signal spaces $S_1,S_2$ and joint law $\pi\in\Delta(\Theta\times S_1\times S_2)$, the **normalized instance** $(\Theta^\dagger,\pi^\dagger)$ has state space $\Theta^\dagger=\{0,1\}$, the same signal spaces, and the law obtained by relabelling the states:
--   $$\pi^\dagger(0,s)=\pi(\theta_1,s),\qquad \pi^\dagger(1,s)=\pi(\theta_2,s)\qquad(s\in S_1\times S_2).$$
--   This is Eq. (4) in the proof of Lemma 3.3. Under $\pi^\dagger$ the reports are the posterior probabilities $p_i=\Pr[\theta=\theta_2\mid s_i]$ of the high state, and the omniscient forecast is $p_{12}=\Pr[\theta=\theta_2\mid s_1,s_2]$. The prior $\lambda^\dagger$ satisfies $\lambda^\dagger(0)=\lambda(\theta_1)$, and conditional independence is preserved.
--
--   **Formalization Note** States are indexed by `Bool` in the mission's `Instance` structure, so $\pi^\dagger$ is literally the same measure; only the state values change to $0$ and $1$.
-- source:
--   arXiv:2604.24517v2, proof of Lemma 3.3, Eq. (4), p. 10

import Mathlib
import Definitions.hex_cd.hex_d0.Def_PriorAgnosticAgg_Instance

universe u

namespace PriorAgnosticAgg

/-- The normalized instance `(Θ†, π†)` of the proof of Lemma 3.3 (arXiv:2604.24517v2, Eq. (4), p. 10):
the same signal spaces and the same joint law `π`, with the state `θ₁` relabelled `0` and the state
`θ₂` relabelled `1`, i.e. state space `Θ† = {0, 1}`. -/
def normInst (I : Instance.{u}) : Instance.{u} :=
  { I with θ₁ := 0, θ₂ := 1, hθ := ⟨le_rfl, zero_le_one, le_rfl⟩ }

end PriorAgnosticAgg


