-- Prove2me | Definitions.hex_c2.hex_d5.Def_SwitchbackFLD_Population
-- name    : SwitchbackFLD_Population
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:52:39.526208+00:00
-- url     : https://prove2.me/theorems/c2d5ae4d-cc50-5513-b0b1-eb5d42366206
-- title:
--   Buyer population, switchback law, sales masses and static demand
-- statement:
--   1. **Population (p. 9, footnotes 2–3).** Buyer identities form a measure space $(\Omega,\mu)$. Each identity $\omega$ has an arrival period $t(\omega)\in\{1,2,\dots\}$, a value $v(\omega)\in[0,V]$, a patience $\gamma(\omega)\in[0,1]$ and a belief about post-experiment prices, which may depend on the design. All of these are measurable in $\omega$. Arrivals have unit mass: $\mu\{t(\omega)=t\}=1$ for every $t\ge1$.
--   2. **Switchback law (p. 13).** Prices are i.i.d. $\sim q$ in every experimental period, and the experiment ends after each period with probability $\delta$, independently. The final period $T$ therefore has $\Pr(T=k)=\delta(1-\delta)^{k-1}$, $k\ge1$, independently of the prices. The expectation of a quantity $f(T,p_1,\dots,p_T)$ is the series $\sum_k\delta(1-\delta)^{k-1}\sum_{i_1..i_k}q_{i_1}\cdots q_{i_k}f(k,p(i_1),\dots,p(i_k))$. *Integrable* means this series converges absolutely.
--   3. **Sales (p. 14).** Along a realized price path, $C_t=\mu\{\omega: t(\omega)\le t,\ \text{first purchase at }t\}$ is the total sales and $N_t=\mu\{\omega:t(\omega)=t,\ \text{buys at }t\}$ the same-day sales. Buyers play the optimal decision of `BuyerModel`. Footnote 5: these sets are measurable for every path and period (`SalesMeasurable`).
--   4. **Static demand (p. 11).** $D_t(p)=1-F_t(p^-)=\mu\{t(\omega)=t,\ v(\omega)\ge p\}$. The average demand is $D(p)=\lim_{T\to\infty}\frac1T\sum_{t=1}^TD_t(p)$ (6), and the demand gradient is $d(p)=D'(p)$ (7).
--
--   **Formalization Note** A horizon-$T$ path is extended arbitrarily beyond $T$; no quantity of the experiment reads those entries. $D$ is a `limUnder`, which is a genuine limit under Assumption 2.
-- source:
--   Wu, Johari, Syrgkanis and Weintraub, Switchback Price Experiments with Forward-Looking Demand, arXiv:2410.14904v2, pp. 9–15 (buyer types, static demand (6)–(7), switchback experiment, sales C_t, N_t)

import Mathlib
import Definitions.hex_40.hex_e0.Def_SwitchbackFLD_BuyerModel

namespace SwitchbackFLD

/-!
# Buyer population, switchback law, sales masses and demand

Wu, Johari, Syrgkanis and Weintraub, *Switchback Price Experiments with Forward-Looking Demand*,
arXiv:2410.14904v2, §3 (buyer types p. 9 and footnote 2; static demand (6), p. 11; the
demand gradient (7), p. 12), §3.2 (switchback experiment, p. 13), §3.3 (sales `C_t`, `N_t`,
pp. 14–15 and footnote 5).

**Formalization Note.**
* Buyer identities form a measure space `(Ω, μ)` (footnote 2). A `Population` carries the
  arrival time `arr`, value `val`, patience `pat` and post-experiment belief `post` of every
  identity. A buyer's post-experiment belief may depend on the design `(S, q, δ)`: Assumption 5
  ties the in-experiment belief to the design, and the paper's own construction (proof of
  Theorem 3, p. 34) uses buyers "who believe that the same i.i.d. two-price randomization
  continues after the experiment ends". `IsModel V` is the model of p. 9: `arr` measurable with values in `{1,2,…}` and unit
  arrival mass `μ{arr = t} = 1` for every `t ≥ 1`; `val ∈ [0,V]`, `pat ∈ [0,1]`, both measurable
  (they have distributions `F_t`, `G_t`); and the belief is measurable in `ω` (footnote 3: a
  measurable map into probability measures), i.e. `ω ↦ κ_n(h)(B)` is measurable for every design,
  history `h` and measurable set `B` (`BeliefMeasurable`). Footnote 5 (measurable sales sets)
  is the separate predicate `SalesMeasurable`.
* A price path is `ι : ℕ → Fin (K+1)`: period `t ≥ 1` posts `S (ι (t−1))`. A path of horizon
  `T` is `i : Fin T → Fin (K+1)`, extended by `extendPath` (entries after `T` are never read by a
  quantity of the experiment). During the experiment (`t ≤ T`) every public history is ongoing.
* `swExp q δ f` is the expectation under the switchback law (p. 13): prices i.i.d. `∼ q`, the
  experiment ends after each period with probability `δ` independently, so the final period `T`
  has `P(T = k+1) = δ(1−δ)^k`, independent of prices, and
  `E[f(T, p_1..p_T)] = Σ_k δ(1−δ)^k Σ_{i : Fin (k+1) → Fin (K+1)} (Π_j q_{i_j}) f(k+1, i)`.
  The buyer population is deterministic (the main model, p. 10). `SwIntegrable` is absolute
  convergence of this series, i.e. integrability of `f`.
* Sales (p. 14): `C_t = μ{ω : t(ω) ≤ t, first purchase at t}` (actions are defined until the
  first purchase, so a buyer contributes once), `N_t = μ{ω : t(ω) = t, buys at t}`.
* Static demand (p. 11): `D_t(p) = 1 − F_t(p−) = μ{t(ω) = t, v(ω) ≥ p}` (unit arrival mass);
  `avgDemand P p` is the Cesàro limit (6), a genuine limit under Assumption 2.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

/-- A continuum of buyers (p. 9): identities in a measure space `(Ω, μ)`, with arrival time,
value, patience and post-experiment belief. -/
structure Population where
  /-- buyer identities -/
  Ω : Type
  /-- the σ-algebra on identities -/
  [mΩ : MeasurableSpace Ω]
  /-- the mass of buyers -/
  μ : Measure Ω
  /-- arrival period `t(ω)` -/
  arr : Ω → ℕ
  /-- value `v(ω)` -/
  val : Ω → ℝ
  /-- patience `γ(ω)` -/
  pat : Ω → ℝ
  /-- belief about post-experiment prices, which may depend on the design `(S, q, δ)` -/
  post : Ω → (K : ℕ) → (Fin (K + 1) → ℝ) → (Fin (K + 1) → ℝ) → ℝ → PostBelief

attribute [instance] Population.mΩ

/-- Footnote 3: every buyer's belief is a measurable function of the identity `ω`. -/
def BeliefMeasurable (P : Population) : Prop :=
  ∀ (K : ℕ) (S q : Fin (K + 1) → ℝ) (δ : ℝ) (n : ℕ) (h : Hist n) (B : Set Entry),
    MeasurableSet B → Measurable fun ω => (P.post ω K S q δ).κ n h B

/-- The model of p. 9 with value bound `V`: measurable types and beliefs, arrivals in `{1,2,…}`
with unit mass per period, values in `[0,V]`, patience in `[0,1]`. -/
def IsModel (V : ℝ) (P : Population) : Prop :=
  Measurable P.arr ∧ Measurable P.val ∧ Measurable P.pat ∧ BeliefMeasurable P ∧
    (∀ ω, 1 ≤ P.arr ω) ∧ (∀ t : ℕ, 1 ≤ t → P.μ {ω | P.arr ω = t} = 1) ∧
    (∀ ω, 0 ≤ P.val ω ∧ P.val ω ≤ V) ∧ (∀ ω, 0 ≤ P.pat ω ∧ P.pat ω ≤ 1)

/-- The ongoing public history through period `m` along the price path `ι`. -/
def pathHist {K : ℕ} (S : Fin (K + 1) → ℝ) (ι : ℕ → Fin (K + 1)) (m : ℕ) : Hist m :=
  fun j => ((S (ι j)).toNNReal, false)

/-- Buyer `ω` buys (if still in the market) in period `t ≥ 1` along the path `ι`, playing the
optimal strategy under design `(S, q, δ)`. There is no period `0`. -/
def BuysAt {K : ℕ} (S q : Fin (K + 1) → ℝ) (δ : ℝ) (P : Population) (ι : ℕ → Fin (K + 1))
    (ω : P.Ω) : ℕ → Prop
  | 0 => False
  | n + 1 => Buys S q δ (P.val ω) (P.pat ω) (P.post ω K S q δ) (pathHist S ι (n + 1))

/-- Period `t` is buyer `ω`'s first purchase: arrived by `t`, buys at `t`, did not buy in any
earlier period since arrival. -/
def FirstBuyAt {K : ℕ} (S q : Fin (K + 1) → ℝ) (δ : ℝ) (P : Population) (ι : ℕ → Fin (K + 1))
    (ω : P.Ω) (t : ℕ) : Prop :=
  P.arr ω ≤ t ∧ BuysAt S q δ P ι ω t ∧ ∀ τ, P.arr ω ≤ τ → τ < t → ¬ BuysAt S q δ P ι ω τ

/-- Total sales mass `C_t` in period `t` (p. 14). -/
noncomputable def totalSales {K : ℕ} (S q : Fin (K + 1) → ℝ) (δ : ℝ) (P : Population)
    (ι : ℕ → Fin (K + 1)) (t : ℕ) : ℝ :=
  (P.μ {ω | FirstBuyAt S q δ P ι ω t}).toReal

/-- Same-day sales mass `N_t` in period `t` (p. 14). -/
noncomputable def sameDaySales {K : ℕ} (S q : Fin (K + 1) → ℝ) (δ : ℝ) (P : Population)
    (ι : ℕ → Fin (K + 1)) (t : ℕ) : ℝ :=
  (P.μ {ω | P.arr ω = t ∧ BuysAt S q δ P ι ω t}).toReal

/-- Footnote 5: the sales sets `C_t`, `N_t` are measurable for every price path and period. -/
def SalesMeasurable {K : ℕ} (S q : Fin (K + 1) → ℝ) (δ : ℝ) (P : Population) : Prop :=
  ∀ (ι : ℕ → Fin (K + 1)) (t : ℕ),
    MeasurableSet {ω | FirstBuyAt S q δ P ι ω t} ∧
      MeasurableSet {ω | P.arr ω = t ∧ BuysAt S q δ P ι ω t}

/-- A horizon-`T` price path, extended (arbitrarily, by index `0`) beyond `T`. -/
def extendPath {K T : ℕ} (i : Fin T → Fin (K + 1)) : ℕ → Fin (K + 1) :=
  fun n => if h : n < T then i ⟨n, h⟩ else 0

/-- Expectation under the switchback law (p. 13) of a quantity `f T ι` of the horizon `T` and
the price path: `P(T = k+1) = δ(1−δ)^k`, prices i.i.d. `∼ q`, independent of `T`. -/
noncomputable def swExp {K : ℕ} (q : Fin (K + 1) → ℝ) (δ : ℝ)
    (f : ℕ → (ℕ → Fin (K + 1)) → ℝ) : ℝ :=
  ∑' k : ℕ, δ * (1 - δ) ^ k *
    ∑ i : Fin (k + 1) → Fin (K + 1), (∏ j, q (i j)) * f (k + 1) (extendPath i)

/-- `f` is integrable under the switchback law: the series defining `swExp` converges
absolutely. -/
def SwIntegrable {K : ℕ} (q : Fin (K + 1) → ℝ) (δ : ℝ) (f : ℕ → (ℕ → Fin (K + 1)) → ℝ) :
    Prop :=
  Summable fun k : ℕ => δ * (1 - δ) ^ k *
    ∑ i : Fin (k + 1) → Fin (K + 1), (∏ j, q (i j)) * |f (k + 1) (extendPath i)|

/-- Static demand of period `t` (p. 11): `D_t(p) = 1 − F_t(p−)`, the mass of period-`t`
arrivals with value at least `p`. -/
noncomputable def staticDemand (P : Population) (t : ℕ) (p : ℝ) : ℝ :=
  (P.μ {ω | P.arr ω = t ∧ p ≤ P.val ω}).toReal

/-- Cesàro average `(1/T) Σ_{t=1}^T x_t`. -/
noncomputable def cesaro (x : ℕ → ℝ) (T : ℕ) : ℝ :=
  1 / (T : ℝ) * ∑ t ∈ Finset.Icc 1 T, x t

/-- Average static demand (6): `D(p) = lim_{T→∞} (1/T) Σ_{t=1}^T D_t(p)`. -/
noncomputable def avgDemand (P : Population) (p : ℝ) : ℝ :=
  limUnder atTop (cesaro fun t => staticDemand P t p)

/-- The demand gradient (7): `d(p) = D′(p)`. -/
noncomputable def demandGradient (P : Population) (p : ℝ) : ℝ :=
  deriv (avgDemand P) p

end SwitchbackFLD


