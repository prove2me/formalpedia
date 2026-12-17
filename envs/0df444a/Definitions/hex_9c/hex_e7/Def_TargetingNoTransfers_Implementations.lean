-- Prove2me | Definitions.hex_9c.hex_e7.Def_TargetingNoTransfers_Implementations
-- name    : TargetingNoTransfers_Implementations
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:40:35.618709+00:00
-- url     : https://prove2.me/theorems/9ce72400-8189-54a6-96c6-ebb8d05da844
-- title:
--   CEEI, Walrasian equilibrium of the representative endowment economy, and the choice-based lottery (Definition 3)
-- statement:
--   For a type law $G$ and supplies $s$:
--   1. **CEEI**: prices $p\in\mathbb R^N_+$ and an allocation rule $x$ with $\int x\,dG=s$ such that for every $\theta\in\Gamma$, $x(\theta)\in\arg\max_{z\in\mathbb R^N_+}\{\theta\cdot z:z\cdot p\le1\}$.
--   2. **Walrasian equilibrium of the representative endowment economy**: $p\in\mathbb R^N_+$ and $x$ with $\int x\,dG=s$ and $x(\theta)\in\arg\max_{z\in\mathbb R^N_+}\{\theta\cdot z:p\cdot z\le p\cdot s\}$.
--   3. **Choice-based lottery**: each type $\theta$ chooses a good $a(\theta)$; with $m_i=G\{a=i\}$, a type choosing $i$ receives $(s_i/m_i)e_i$, $s_i/0=+\infty$. A **pure-strategy Nash equilibrium** is a profile $a$ such that no type gains by choosing another good with the masses held fixed: $\theta_j s_j/m_j\le\theta_{a(\theta)}s_{a(\theta)}/m_{a(\theta)}$ (in $[0,\infty]$).
--
--   **Formalization Note** Payoffs of the lottery are computed in $[0,\infty]$, so $s_j/m_j=\infty$ when $m_j=0$ and $0\cdot\infty=0$. The induced allocation is recorded as the real vector $(s_i/m_i)e_i$, which is meaningful when $m_i>0$ (true in every equilibrium).
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Definition 3, pp. 13–14

import Mathlib
import Definitions.hex_70.hex_1f.Def_TargetingNoTransfers_Simplex
import Definitions.hex_87.hex_63.Def_TargetingNoTransfers_Problem1

open MeasureTheory

namespace TargetingNoTransfers

/-!
# Implementations (Definition 3): CEEI, the representative endowment economy, the choice-based
# lottery

Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7, Definition 3 (pp. 13–14).

**Formalization Note.**
* The type law is an arbitrary measure `G` on `ℝ^N` (concentrated on `Γ` in every use).
* (i) CEEI `(p, x)`: `p ∈ ℝ^N_+`, `x` an allocation rule whose supply constraints bind
  (`∫ x_i dG = s_i`, integrable), and for every `θ ∈ Γ`, `x(θ)` maximizes `θ · z` over
  `{z ∈ ℝ^N_+ : z · p ≤ 1}` (it is in that set and no element of it does better).
* (ii) Walrasian equilibrium of the representative endowment economy: markets clear
  (`∫ x dG = s`) and `x(θ) ∈ argmax{θ · z : z ∈ ℝ^N_+, p · z ≤ p · s}`.
* (iii) Choice-based lottery: a strategy profile `a : Γ → {goods}`; `m_i = G{a = i}`; an agent
  who chooses `i` receives `(s_i/m_i) e_i`. Payoffs are computed in `[0, ∞]` so that
  `s_i/m_i = +∞` when `m_i = 0`, as in the paper (and `θ_i · ∞ = 0` when `θ_i = 0`). A pure-strategy
  Nash equilibrium: no type gains by choosing another good, the masses `m` held fixed (a single
  agent has mass zero, p. 47). `lotteryAlloc` is the induced allocation as a real vector
  (`m_i > 0` in every equilibrium).
-/

/-- Definition 3(i): `(p, x)` is a competitive equilibrium with equal incomes. -/
def IsCEEI {N : ℕ} (G : Measure (Pt N)) (s p : Pt N) (x : Pt N → Pt N) : Prop :=
  (∀ i, 0 ≤ p i) ∧ IsAllocation x ∧
    (∀ i, Integrable (fun θ => x θ i) G ∧ ∫ θ, x θ i ∂G = s i) ∧
    ∀ θ ∈ simplex N, dot (x θ) p ≤ 1 ∧
      ∀ z : Pt N, (∀ i, 0 ≤ z i) → dot z p ≤ 1 → dot θ z ≤ dot θ (x θ)

/-- Definition 3(ii): `(p, x)` is a Walrasian equilibrium of the representative endowment
economy. -/
def IsWalrasianRE {N : ℕ} (G : Measure (Pt N)) (s p : Pt N) (x : Pt N → Pt N) : Prop :=
  (∀ i, 0 ≤ p i) ∧ IsAllocation x ∧
    (∀ i, Integrable (fun θ => x θ i) G ∧ ∫ θ, x θ i ∂G = s i) ∧
    ∀ θ ∈ simplex N, dot p (x θ) ≤ dot p s ∧
      ∀ z : Pt N, (∀ i, 0 ≤ z i) → dot p z ≤ dot p s → dot θ z ≤ dot θ (x θ)

/-- The mass `m_i` of agents choosing good `i` under the profile `a`. -/
noncomputable def lotteryMass {N : ℕ} (G : Measure (Pt N)) (a : Pt N → Fin N) (i : Fin N) :
    ENNReal :=
  G {θ | a θ = i}

/-- Payoff of type `θ` from choosing good `j`, the masses fixed: `θ_j · s_j / m_j ∈ [0, ∞]`. -/
noncomputable def lotteryPayoff {N : ℕ} (G : Measure (Pt N)) (s : Pt N) (a : Pt N → Fin N)
    (θ : Pt N) (j : Fin N) : ENNReal :=
  ENNReal.ofReal (θ j) * (ENNReal.ofReal (s j) / lotteryMass G a j)

/-- Definition 3(iii): `a` is a pure-strategy Nash equilibrium of the choice-based lottery. -/
def IsLotteryNE {N : ℕ} (G : Measure (Pt N)) (s : Pt N) (a : Pt N → Fin N) : Prop :=
  ∀ θ ∈ simplex N, ∀ j, lotteryPayoff G s a θ j ≤ lotteryPayoff G s a θ (a θ)

/-- The allocation `(s_i / m_i) e_i` induced by the profile `a` (for `m_i > 0`). -/
noncomputable def lotteryAlloc {N : ℕ} (G : Measure (Pt N)) (s : Pt N) (a : Pt N → Fin N)
    (θ : Pt N) : Pt N :=
  (s (a θ) / (lotteryMass G a (a θ)).toReal) • basisVec (a θ)

end TargetingNoTransfers


