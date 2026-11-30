-- Prove2me | Definitions.hex_e8.hex_c0.Def_CapacitatedInventory_Discounted_ControlledSystem
-- name    : CapacitatedInventory_Discounted_ControlledSystem
-- status  : Definition
-- author  : @naimengye
-- created : 2026-11-25T18:19:32.859422+00:00
-- url     : https://prove2.me/theorems/e8c01007-4cfb-455d-9ccd-9bd65205c3ba
-- title:
--   Discounted cost of a stochastic control system with i.i.d. disturbances
-- statement:
--   General objects for a discrete-time stochastic control problem with i.i.d. disturbances, used to define the costs of the inventory model.
--
--   1. **i.i.d. sequence law.** For a probability law $\mu$ on a measurable space $W$, $\mu^{\otimes\mathbb N}$ is the infinite product measure on the sequence space $W^{\mathbb N}$: the law of an i.i.d. sequence $(w_0, w_1, \dots)$ whose terms all have law $\mu$.
--   2. **Trajectory.** For dynamics $f : X\times A\times W\to X$, a Markov policy sequence $\pi = (\pi_0, \pi_1, \dots)$ with $\pi_t : X\to A$, an initial state $x$ and a disturbance sequence $w$, the trajectory is $x_0 = x$, $a_t = \pi_t(x_t)$, $x_{t+1} = f(x_t, a_t, w_t)$.
--   3. **Costs.** For a stage cost $g : X\times A\to[0,\infty]$ and a discount factor $\alpha\in[0,\infty]$, the expected $n$-period and infinite-horizon discounted costs are
--   $$\mathbb E\Big[\sum_{t=0}^{n-1}\alpha^t g(x_t,a_t)\Big] \qquad\text{and}\qquad \mathbb E\Big[\sum_{t=0}^{\infty}\alpha^t g(x_t,a_t)\Big],$$
--   the expectation taken over $w\sim\mu^{\otimes\mathbb N}$.
--
--   Because the stage costs are nonnegative, the partial sums are nondecreasing; the infinite sum is their limit, and by monotone convergence its expectation is the limit of the expected partial sums. This is the setting of the "basic problem" of stochastic dynamic programming with nonnegative costs.
--
--   **Formalization Note** Costs are valued in $[0,\infty]$ (`ℝ≥0∞`) and expectations are lower Lebesgue integrals, so no integrability side condition is needed and an infinite cost is represented as $\infty$.
-- source:
--   Federgruen & Zipkin (1986), An Inventory Model with Limited Production Capacity and Uncertain Demands II. The Discounted-Cost Criterion, Math. Oper. Res. 11(2) 208-215, doi:10.1287/moor.11.2.208 (published version), Section 2, p. 209 (PDF p. 2): the costs B_t(x | δ̄, D̄) and B(x | δ̄); general stochastic-control setting

import Mathlib

open MeasureTheory
open scoped ENNReal

namespace CapacitatedInventory.Discounted

/-- The law of an i.i.d. sequence `(w₀, w₁, …)` whose terms all have law `μ`: the infinite product
measure `μ ⊗ μ ⊗ ⋯` on the sequence space `ℕ → W`. (Mathlib's `Measure.infinitePi`; it is a
probability measure whenever `μ` is.) -/
noncomputable def iidSeqLaw {W : Type*} [MeasurableSpace W] (μ : Measure W) : Measure (ℕ → W) :=
  Measure.infinitePi (fun _ : ℕ => μ)

/-- State trajectory of the discrete-time stochastic system `x_{t+1} = f(x_t, a_t, w_t)` driven by
the disturbance sequence `w`, when the action in period `t` is `a_t = π t x_t` (a Markov policy
sequence `π`), started from `x₀ = x`. -/
def stateSeq {X A W : Type*} (f : X → A → W → X) (π : ℕ → X → A) (x : X) (w : ℕ → W) : ℕ → X
  | 0 => x
  | t + 1 => f (stateSeq f π x w t) (π t (stateSeq f π x w t)) (w t)

/-- Expected discounted cost of the first `n` periods (`t = 0, …, n-1`) of the system
`x_{t+1} = f(x_t, a_t, w_t)` with i.i.d. disturbances of law `μ`, nonnegative stage cost
`g(x_t, a_t)` and discount factor `α`, under the policy sequence `π`, from `x₀ = x`. -/
noncomputable def horizonCost {X A W : Type*} [MeasurableSpace W] (μ : Measure W)
    (f : X → A → W → X) (g : X → A → ℝ≥0∞) (α : ℝ≥0∞) (π : ℕ → X → A) (n : ℕ) (x : X) :
    ℝ≥0∞ :=
  ∫⁻ w, ∑ t ∈ Finset.range n, α ^ t * g (stateSeq f π x w t) (π t (stateSeq f π x w t))
    ∂(iidSeqLaw μ)

/-- Expected infinite-horizon discounted cost `E[∑_{t ≥ 0} α^t g(x_t, a_t)]` of the system
`x_{t+1} = f(x_t, a_t, w_t)` with i.i.d. disturbances of law `μ` and nonnegative stage cost `g`,
under the policy sequence `π`, from `x₀ = x`. With nonnegative terms the partial sums are
nondecreasing, so this is also the expectation of the limit (superior) of the partial sums. -/
noncomputable def discountedCost {X A W : Type*} [MeasurableSpace W] (μ : Measure W)
    (f : X → A → W → X) (g : X → A → ℝ≥0∞) (α : ℝ≥0∞) (π : ℕ → X → A) (x : X) : ℝ≥0∞ :=
  ∫⁻ w, ∑' t, α ^ t * g (stateSeq f π x w t) (π t (stateSeq f π x w t)) ∂(iidSeqLaw μ)

end CapacitatedInventory.Discounted


