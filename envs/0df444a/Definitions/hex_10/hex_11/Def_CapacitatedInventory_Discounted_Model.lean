-- Prove2me | Definitions.hex_10.hex_11.Def_CapacitatedInventory_Discounted_Model
-- name    : CapacitatedInventory_Discounted_Model
-- status  : Definition
-- author  : @naimengye
-- created : 2026-11-25T18:24:56.632524+00:00
-- url     : https://prove2.me/theorems/10119284-ba21-48bf-ac25-a325e2e4114f
-- title:
--   Capacitated inventory model: data, Assumptions 1–3, base-stock policies, policy costs
-- statement:
--   The single-item, periodic-review production/inventory model of Federgruen and Zipkin with limited production capacity, linear order costs, convex one-period costs, i.i.d. demands and backlogging.
--
--   **Data.** A per-unit order cost $c$, a discount factor $\alpha$, a one-period expected cost function $G:\mathbb R\to\mathbb R$ of the post-order inventory level, a positive integer $p$ (the growth exponent), and the law $\mu$ of the one-period demand $D$. The production capacity $b$ is a separate parameter, so that the model can be compared across capacities.
--
--   **Standing assumptions** (Section 2):
--   1. $c\ge 0$ and $0<\alpha<1$.
--   2. $D$ is nonnegative and has a density: $\mu$ is a probability measure with $\mu((-\infty,0))=0$, absolutely continuous with respect to Lebesgue measure.
--   3. Assumption 1: (a) $\lim_{|y|\to\infty}G(y) = \lim_{|y|\to\infty}[cy+G(y)] = \infty$; (b) $G$ is continuously differentiable, nonnegative and convex.
--   4. Assumption 2: $G(y) = O(|y|^p)$ as $|y|\to\infty$ for some positive integer $p$.
--   5. Assumption 3: $D$ has finite moments $E[D^q]$ of all orders $q\le p$.
--
--   **Feasible actions and policies.** From inventory $x$, the feasible post-order levels are $Y(x)=\{y : x\le y\le x+b\}$. A policy sequence $\bar\delta = (\delta_0,\delta_1,\dots)$ is a sequence of Borel measurable maps $\delta_t:\mathbb R\to\mathbb R$ with $\delta_t(x)\in Y(x)$ for all $x$ (the paper's class $\Delta$ of pure, measurable one-period policies). The **modified base-stock policy** with critical number $\bar y$ is
--   $$\delta[\bar y](x) = \begin{cases}\min(\bar y, x+b), & x<\bar y,\\ x, & x\ge \bar y,\end{cases}$$
--   i.e. $\delta[\bar y](x) = \max(x, \min(\bar y, x+b))$; used in every period it is the stationary policy $\delta[\bar y]$.
--
--   **Dynamics and costs.** Starting from $x_0=x$, the policy chooses $y_t = \delta_t(x_t)$ and stockouts are backordered: $x_{t+1} = y_t - D_t$. The period cost is $c(y_t-x_t) + G(y_t)\ge 0$. The expected discounted cost of $\bar\delta$ from $x$ is
--   $$B(x\mid\bar\delta) = \mathbb E\Big[\sum_{t=0}^\infty \alpha^t\big(c(y_t-x_t)+G(y_t)\big)\Big],$$
--   and the expected $n$-period cost sums the periods $t=0,\dots,n-1$. A policy sequence $\bar\delta$ is **optimal** if $B(x\mid\bar\delta)\le B(x\mid\bar\delta')$ for every initial inventory $x\in\mathbb R$ and every policy sequence $\bar\delta'$.
--
--   **Formalization Note** Costs take values in $[0,\infty]$; the period cost is passed through $\max(\cdot,0)$, which changes nothing for feasible actions under the standing assumptions. The paper's $B(x\mid\bar\delta) = E\limsup_t B_t$ equals the expectation of the infinite sum because the partial sums are nondecreasing. The capacity condition $0<b$ appears as a hypothesis of each theorem.
-- source:
--   Federgruen & Zipkin (1986), An Inventory Model with Limited Production Capacity and Uncertain Demands II. The Discounted-Cost Criterion, Math. Oper. Res. 11(2) 208-215, doi:10.1287/moor.11.2.208 (published version), Section 1 p. 208 (PDF p. 1) and Section 2 p. 209 (PDF p. 2): notation, Assumptions 1-3, the policy class Δ, B(x | δ̄), δ[ȳ]

import Mathlib
import Definitions.hex_e8.hex_c0.Def_CapacitatedInventory_Discounted_ControlledSystem

open MeasureTheory Filter
open scoped ENNReal

namespace CapacitatedInventory.Discounted

/-- The data of the capacitated inventory model of Federgruen–Zipkin (1986), except the
production capacity `b`, which is kept as a separate parameter so that the model can be compared
across capacities:
* `c` — per-unit order (production) cost;
* `α` — discount factor;
* `G` — one-period expected cost function (exclusive of order costs), a function of the
  post-order inventory level `y`;
* `p` — the growth exponent of Assumption 2 (and the moment order of Assumption 3);
* `μ` — the law of the one-period demand `D`. -/
structure Data where
  c : ℝ
  α : ℝ
  G : ℝ → ℝ
  p : ℕ
  μ : Measure ℝ

/-- The standing assumptions of Section 2 (Notation and Assumptions 1–3): `c ≥ 0`, `0 < α < 1`;
the demand `D` is a nonnegative random variable with a density; Assumption 1 (a) `G(y) → ∞` and
`cy + G(y) → ∞` as `|y| → ∞`, (b) `G` is `C¹`, nonnegative and convex; Assumption 2
`G(y) = O(|y|^p)` as `|y| → ∞` for a positive integer `p`; Assumption 3 `D` has finite moments of
all orders up to `p`. (The capacity condition `0 < b` is a separate hypothesis.) -/
structure Data.Standing (M : Data) : Prop where
  c_nonneg : 0 ≤ M.c
  α_pos : 0 < M.α
  α_lt_one : M.α < 1
  μ_prob : IsProbabilityMeasure M.μ
  demand_nonneg : M.μ (Set.Iio 0) = 0
  demand_density : M.μ ≪ volume
  G_tendsto : Tendsto M.G (cocompact ℝ) atTop
  cG_tendsto : Tendsto (fun y => M.c * y + M.G y) (cocompact ℝ) atTop
  G_contDiff : ContDiff ℝ 1 M.G
  G_nonneg : ∀ y, 0 ≤ M.G y
  G_convex : ConvexOn ℝ Set.univ M.G
  p_pos : 0 < M.p
  G_growth : M.G =O[cocompact ℝ] (fun y => |y| ^ M.p)
  moments : ∀ q : ℕ, q ≤ M.p → Integrable (fun d : ℝ => d ^ q) M.μ

/-- `Y(x) = {y : x ≤ y ≤ x + b}`: the feasible post-order inventory levels from inventory `x`
under production capacity `b`. -/
def feasibleSet (b x : ℝ) : Set ℝ := Set.Icc x (x + b)

/-- The (one-period) modified base-stock policy `δ[ȳ]` with critical number `ȳ` and capacity `b`:
if `x < ȳ` produce up to `ȳ`, or as close to it as the capacity allows (`y = min(ȳ, x + b)`);
otherwise do not produce (`y = x`). -/
def baseStock (b ybar x : ℝ) : ℝ := max x (min ybar (x + b))

/-- `π` is a policy sequence (a sequence of pure, measurable one-period policies of the class
`Δ`) for capacity `b`: each `π t : ℝ → ℝ` is Borel measurable and prescribes a feasible
post-order level `π t x ∈ Y(x)`. -/
def IsPolicySeq (b : ℝ) (π : ℕ → ℝ → ℝ) : Prop :=
  ∀ t, Measurable (π t) ∧ ∀ x, π t x ∈ feasibleSet b x

/-- The stationary policy sequence that uses the one-period policy `δ` in every period. -/
def stationary (δ : ℝ → ℝ) : ℕ → ℝ → ℝ := fun _ => δ

/-- Inventory dynamics with backlogging: next period's inventory is `x_{t+1} = y_t - D_t`. -/
def dynamics (_x y d : ℝ) : ℝ := y - d

/-- Period cost `c (y - x) + G(y)` of raising inventory from `x` to `y` (nonnegative for
feasible `y ≥ x` under the standing assumptions). -/
noncomputable def stageCost (M : Data) (x y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (M.c * (y - x) + M.G y)

/-- `B(x | π)`: the expected discounted cost `E[∑_{t≥0} α^t (c (y_t - x_t) + G(y_t))]` of the
policy sequence `π` from initial inventory `x₀ = x`, with `y_t = π t x_t`,
`x_{t+1} = y_t - D_t` and i.i.d. demands `D_t` of law `μ`. -/
noncomputable def cost (M : Data) (π : ℕ → ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  discountedCost M.μ dynamics (stageCost M) (ENNReal.ofReal M.α) π x

/-- Expected discounted cost of the first `n` periods `t = 0, …, n-1` of the policy sequence
`π` from initial inventory `x`. -/
noncomputable def nPeriodCost (M : Data) (π : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ≥0∞ :=
  horizonCost M.μ dynamics (stageCost M) (ENNReal.ofReal M.α) π n x

/-- A policy sequence `π` is optimal (for capacity `b`) if it is a policy sequence and its
expected discounted cost is the least among all policy sequences, from every initial inventory:
`B(x | π) ≤ B(x | π')` for every `x ∈ ℝ` and every policy sequence `π'`. -/
def IsOptimal (M : Data) (b : ℝ) (π : ℕ → ℝ → ℝ) : Prop :=
  IsPolicySeq b π ∧ ∀ x : ℝ, ∀ π' : ℕ → ℝ → ℝ, IsPolicySeq b π' → cost M π x ≤ cost M π' x

end CapacitatedInventory.Discounted


