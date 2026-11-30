-- Prove2me | Definitions.hex_a8.hex_2d.Def_CapacitatedInventory_Discounted_Cycle
-- name    : CapacitatedInventory_Discounted_Cycle
-- status  : Definition
-- author  : @naimengye
-- created : 2026-11-25T18:29:24.155956+00:00
-- url     : https://prove2.me/theorems/a82d320e-02e8-5b05-b14d-1f37b596c14c
-- title:
--   Cycle quantities $T$, $Q_t$, $C$, $H$, $\beta$ of a modified base-stock policy
-- statement:
--   The quantities of Section 5 describing one regeneration cycle of the stationary modified base-stock policy $\delta[\bar y]$. Write $D^{(i)} = D_0+\dots+D_{i-1}$ for the cumulative demand of the first $i$ periods ($D^{(0)}=0$).
--
--   1. **Cycle length.** Under $\delta[\bar y]$ started at $x_0 = \bar y$, $T$ is the first period $t\ge 1$ with $y_t = \bar y$, and $T=\infty$ if there is none.
--   2. **Discount of a cycle.** $\beta = \mathbb E[\alpha^T] = \sum_{t\ge 1}\alpha^t\Pr\{T=t\}$, with $\alpha^\infty = 0$.
--   3. **The measures $Q_t$.** For $t\ge 0$, $Q_t$ is the (defective) measure on $\mathbb R$
--   $$Q_t(A) = \Pr\{D^{(i)} - ib > 0 \text{ for } i=1,\dots,t-1,\ D^{(t)} - tb\in A\},$$
--   whose distribution function is the paper's $Q_t(w) = \Pr\{D^{(i)}-ib>0,\ i=1,\dots,t-1,\ D^{(t)}-tb\le w\}$. For $t=0$ this is the unit mass at $0$.
--   4. **Final order cost and cycle cost.**
--   $$C = \sum_{t\ge1}\alpha^t\int_{(-b,0]} c(b+w)\,dQ_t(w),\qquad H(y) = G(y) + \sum_{t\ge 1}\alpha^t\int_{(0,\infty)}\big[cb + G(y-w)\big]\,dQ_t(w) + C.$$
--   $H(\bar y)$ is the expected discounted cost of one cycle of $\delta[\bar y]$, including the order cost in period $T$ but not $G(y_T)$.
--   5. **The measure $\bar Q = \sum_{t\ge 0}\alpha^t Q_t$**, used in Corollary 1.
--
--   **Formalization Note** $C$ and $H$ are computed in $[0,\infty]$ (all integrands are nonnegative), $\beta$ is the real value of a sum that is at most $1$, and $T$ takes values in $\{1,2,\dots\}\cup\{\infty\}$. For $t\ge1$ the measure $Q_t$ has no atoms, because $D$ has a density, so the choice of open or closed endpoints in the paper's Stieltjes integrals $\int_{-b}^0$ and $\int_0^\infty$ does not matter. The paper also writes "$\beta < \alpha$"; since $T\ge 1$, only $\beta\le\alpha$ holds in general (with equality when $D\le b$ almost surely, e.g. $D$ uniform on $[0,b/2]$, where $T=1$ surely). That inequality is not part of these definitions; Theorem 7's item asserts the corrected $\beta\le\alpha$.
-- source:
--   Federgruen & Zipkin (1986), An Inventory Model with Limited Production Capacity and Uncertain Demands II. The Discounted-Cost Criterion, Math. Oper. Res. 11(2) 208-215, doi:10.1287/moor.11.2.208 (published version), Section 5, p. 213 (PDF p. 6): T, Q_t, C, H(ȳ), β; p. 214 (PDF p. 7): Q_0 in Corollary 1

import Mathlib
import Definitions.hex_10.hex_11.Def_CapacitatedInventory_Discounted_Model

open MeasureTheory
open scoped ENNReal

namespace CapacitatedInventory.Discounted

/-- `D^{(i)} = D_0 + ⋯ + D_{i-1}`: cumulative demand of the first `i` periods along the demand
sequence `ω` (`D^{(0)} = 0`). -/
def cumDemand (i : ℕ) (ω : ℕ → ℝ) : ℝ := ∑ j ∈ Finset.range i, ω j

/-- The cycle length `T` of the modified base-stock policy `δ[ȳ]` started at `x₀ = ȳ` along the
demand sequence `ω`: the first period `t ≥ 1` with `y_t = ȳ`, and `T = ∞` if there is none
(the infimum of the empty set in `ℕ∞` is `⊤`). -/
noncomputable def cycleLength (b ybar : ℝ) (ω : ℕ → ℝ) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : 1 ≤ t ∧
      baseStock b ybar (stateSeq dynamics (stationary (baseStock b ybar)) ybar ω t) = ybar),
    (t : ℕ∞)

/-- `β = E[α^T]` for the cycle length `T` of `δ[ȳ]` (with `α^∞ = 0`), i.e.
`β = ∑_{t ≥ 1} α^t Pr{T = t}`. -/
noncomputable def cycleDiscount (M : Data) (b ybar : ℝ) : ℝ :=
  (∑' t : ℕ, ENNReal.ofReal (M.α ^ t) * iidSeqLaw M.μ {ω | cycleLength b ybar ω = (t : ℕ∞)}).toReal

/-- The (defective) measure `Q_t` on `ℝ`:
`Q_t(A) = Pr{D^{(i)} - i b > 0 for i = 1, …, t-1, and D^{(t)} - t b ∈ A}`; its distribution
function is the paper's `Q_t(w) = Pr{D^{(i)} - i b > 0, i = 1, …, t-1, D^{(t)} - t b ≤ w}`.
For `t = 0` this is the unit mass at `0`. -/
noncomputable def cycleQ (M : Data) (b : ℝ) (t : ℕ) : Measure ℝ :=
  ((iidSeqLaw M.μ).restrict {ω | ∀ i : ℕ, 1 ≤ i → i < t → 0 < cumDemand i ω - i * b}).map
    (fun ω => cumDemand t ω - t * b)

/-- `C = ∑_{t ≥ 1} α^t ∫_{(-b, 0]} c (b + w) dQ_t(w)`: the discounted final expected order cost
of a cycle. -/
noncomputable def cycleC (M : Data) (b : ℝ) : ℝ≥0∞ :=
  ∑' t : ℕ, ENNReal.ofReal (M.α ^ (t + 1)) *
    ∫⁻ w in Set.Ioc (-b) 0, ENNReal.ofReal (M.c * (b + w)) ∂(cycleQ M b (t + 1))

/-- `H(y) = G(y) + ∑_{t ≥ 1} α^t ∫_{(0, ∞)} [c b + G(y - w)] dQ_t(w) + C`: the expected
discounted cost of one cycle of `δ[y]` (including the order cost of period `T`, excluding
`G(y_T)`), computed in `[0, ∞]`. -/
noncomputable def cycleH (M : Data) (b : ℝ) (y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (M.G y) +
    (∑' t : ℕ, ENNReal.ofReal (M.α ^ (t + 1)) *
      ∫⁻ w in Set.Ioi 0, ENNReal.ofReal (M.c * b + M.G (y - w)) ∂(cycleQ M b (t + 1))) +
    cycleC M b

/-- The measure `∑_{t ≥ 0} α^t Q_t` on `ℝ` (with `Q_0` the unit mass at `0`). -/
noncomputable def discountedQ (M : Data) (b : ℝ) : Measure ℝ :=
  Measure.sum (fun t : ℕ => ENNReal.ofReal (M.α ^ t) • cycleQ M b t)

end CapacitatedInventory.Discounted


