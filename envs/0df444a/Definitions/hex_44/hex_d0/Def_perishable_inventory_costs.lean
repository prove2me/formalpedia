-- Prove2me | Definitions.hex_44.hex_d0.Def_perishable_inventory_costs
-- name    : perishable_inventory_costs
-- status  : Definition
-- author  : @Ming Hu
-- created : 2026-11-25T01:07:09.711956+00:00
-- url     : https://prove2.me/theorems/44d05bf7-0f82-4b5a-be87-9ecc4e0f19fc
-- title:
--   Demand environments, admissible policies and long-run average costs for perishable inventory
-- statement:
--   This file defines the stochastic model and the cost benchmarks of the source paper on top of the sample-path dynamics in `perishable_inventory_dynamics`.
--
--   1. **Demand environment.** For a probability measure $\mu$ on $\mathbb R$, a demand environment is a probability space $(\Omega,\mathcal F,P)$ with a filtration $(\mathcal F_t)_{t\ge0}$ and demands $D_0,D_1,\dots$ such that each $D_t$ has law $\mu$, is $\mathcal F_{t+1}$-measurable, and is independent of $\mathcal F_t$. The $\sigma$-algebra $\mathcal F_t$ is the information available when the order of period $t$ is placed: past demands and any independent randomization. The demands are then i.i.d. with law $\mu$.
--   2. **Policies.** An admissible policy chooses a target $y_t$ that is $\mathcal F_t$-measurable; the store orders $(y_t-I_t)^+$. Since the age profile and the past orders are functions of past demands and past targets, a policy may use them.
--   3. **Average cost.** For a target process $y$, $C=\limsup_{n\to\infty}\frac1n\,\mathbb E\sum_{t<n}c_t$, a value in $[0,\infty]$.
--   4. **Unrestricted optimum.** $C^*$ is the infimum of $C$ over all demand environments for $\mu$ and all admissible policies on them.
--   5. **Costs with $K$ levels.** $C_K$ is the same infimum restricted to policies whose targets always lie in a set of at most $K$ real numbers fixed in advance; $C_1$ is the best base-stock cost.
--   6. **Newsvendor quantities.** $g(y)=h\,\mathbb E(y-D)^++p\,\mathbb E(D-y)^+$ with $D\sim\mu$; the newsvendor target $z^*=\inf\{y\ge0:\mathbb P(D\le y)\ge p/(p+h)\}$; and the one-period newsvendor cost $B=g(z^*)$.
--   7. **Expiry frequency.** $b(s)=\limsup_{n\to\infty}\frac1n\sum_{t<n}\mathbb P(E_t>0)$ when the store always orders up to $s$: the long-run fraction of periods in which some units expire.
--   8. **Target of Proposition 4.** $s_0=\inf\{s\ge0:(p+h)\,\mathbb P(D\le s)+w\,\mathbb P(D_0+\cdots+D_{m-1}\le s)\ge p\}$.
--   9. **Factor of Theorem 4.** $\Gamma_K(m)=\frac{m-1}{\omega_K}\log\frac{m-1}{m-e^{\omega_K}}$ with $\omega_K=\frac{\log m}{K}$.
--
--   **Formalization Note** The environment is the structure `DemandEnv μ` (sample space in `Type`), a policy is `Policy S`, and the quantities above are `avgCost`, `optCost`, `menuCost`, `mismatch`, `nvTarget`, `nvCost`, `expiryFrequency`, `additiveTarget` and `menuFactor`. Costs are embedded in $[0,\infty]$ with `ENNReal.ofReal`, which is exact because the period cost is nonnegative. A policy is described by targets rather than orders, which loses nothing because an order $q_t\ge0$ is the target $I_t+q_t$. The quantities $b(s)$ and $s_0$ are computed in a given environment, and their values depend only on $\mu$ and $m$.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Section 3 (model and costs, pp. 6-7), Section 4.4 (b(z*), p. 15; Proposition 4, p. 17) and Section 5 (Theorem 4, p. 21).

import Mathlib
import Definitions.hex_90.hex_e1.Def_perishable_inventory_dynamics

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

/-! # Demand environments, policies and long-run average costs

Source: M. Hu (2026), "A 1.582 Guarantee for Base-Stock Policies in Perishable Inventory Systems
with Lost Sales", Section 3, Section 4.3 (`b(z)`, Proposition 4) and Theorem 3. -/

/-- A demand environment for i.i.d. demand with law `μ`: a probability space `(Ω, P)` with a
filtration `𝓕`, where `𝓕 t` is the information available when the order of period `t` is placed
(past demands and any independent randomization), and `D t` is the demand of period `t`. Each
`D t` has law `μ`, is known from period `t + 1` on (`𝓕 (t + 1)`-measurable), and is independent
of `𝓕 t`; in particular, the demands are i.i.d. with law `μ`. -/
structure DemandEnv (μ : Measure ℝ) where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  P : Measure Ω
  [isProb : IsProbabilityMeasure P]
  𝓕 : Filtration ℕ mΩ
  D : ℕ → Ω → ℝ
  meas : ∀ t, Measurable[𝓕 (t + 1)] (D t)
  law : ∀ t, P.map (D t) = μ
  indep : ∀ t, Indep (MeasurableSpace.comap (D t) inferInstance) (𝓕 t) P

attribute [instance] DemandEnv.mΩ DemandEnv.isProb

/-- An admissible policy on an environment `S`: in each period `t` it chooses a target `y t`
using only the information `𝓕 t`; the store then orders `max 0 (y t - I_t)`, so stock after
ordering is `max I_t (y t)`. -/
structure Policy {μ : Measure ℝ} (S : DemandEnv μ) where
  y : ℕ → S.Ω → ℝ
  adapted : ∀ t, Measurable[S.𝓕 t] (y t)

/-- Expected long-run average cost `C = limsup_n n⁻¹ E ∑_{t<n} c_t` of a target process `y`
on the environment `S`, as a value in `[0, ∞]`. -/
noncomputable def avgCost {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (h p w : ℝ)
    (y : ℕ → S.Ω → ℝ) : ℝ≥0∞ :=
  limsup (fun n : ℕ => (n : ℝ≥0∞)⁻¹ *
    ∫⁻ ω, ∑ t ∈ Finset.range n,
      ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω) (fun k => y k ω) t) ∂S.P) atTop

/-- The unrestricted optimum `O`: the infimum of the average cost over all demand environments
for `μ` and all admissible policies on them. -/
noncomputable def optCost (μ : Measure ℝ) (m : ℕ) (h p w : ℝ) : ℝ≥0∞ :=
  ⨅ (S : DemandEnv μ) (π : Policy S), avgCost S m h p w π.y

/-- `C_K`: the best average cost when the manager fixes a set `T` of at most `K` target values
before operation and, in every period, chooses a target from `T` using the full observed
history. `C_1` is the best base-stock cost. -/
noncomputable def menuCost (μ : Measure ℝ) (m : ℕ) (h p w : ℝ) (K : ℕ) : ℝ≥0∞ :=
  ⨅ (S : DemandEnv μ) (T : Finset ℝ) (_ : T.card ≤ K) (π : Policy S)
    (_ : ∀ t ω, π.y t ω ∈ T), avgCost S m h p w π.y

/-- Expected holding and lost-sales cost of one period at stock `y`:
`g(y) = h E(y - D)⁺ + p E(D - y)⁺` with `D ∼ μ`. -/
noncomputable def mismatch (μ : Measure ℝ) (h p y : ℝ) : ℝ :=
  ∫ x, (h * max 0 (y - x) + p * max 0 (x - y)) ∂μ

/-- The newsvendor target `z = inf {y ≥ 0 : P(D ≤ y) ≥ p / (p + h)}`. -/
noncomputable def nvTarget (μ : Measure ℝ) (h p : ℝ) : ℝ :=
  sInf {y : ℝ | 0 ≤ y ∧ p / (p + h) ≤ (μ (Set.Iic y)).toReal}

/-- The one-period newsvendor cost `B = g(z)`. -/
noncomputable def nvCost (μ : Measure ℝ) (h p : ℝ) : ℝ :=
  mismatch μ h p (nvTarget μ h p)

/-- `b(s)`: the long-run fraction of periods in which some units expire when the store always
orders up to `s`, as `limsup_n n⁻¹ ∑_{t<n} P(E_t > 0)`. -/
noncomputable def expiryFrequency {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (s : ℝ) : ℝ≥0∞ :=
  limsup (fun n : ℕ => (n : ℝ≥0∞)⁻¹ *
    ∑ t ∈ Finset.range n, S.P {ω | 0 < expiry m (fun k => S.D k ω) (fun _ => s) t}) atTop

/-- The order-up-to level `s₀` of Proposition 4:
`s₀ = inf {s ≥ 0 : (p + h) P(D ≤ s) + w P(D₁ + ⋯ + D_m ≤ s) ≥ p}`. -/
noncomputable def additiveTarget {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (h p w : ℝ) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ p ≤ (p + h) * (μ (Set.Iic s)).toReal +
    w * (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s}).toReal}

/-- The factor `R_K(m) = ((m - 1) / δ) log ((m - 1) / (m - e^δ))` with `δ = (log m) / K` of
Theorem 3. -/
noncomputable def menuFactor (m K : ℕ) : ℝ :=
  ((m : ℝ) - 1) / (Real.log m / K) *
    Real.log (((m : ℝ) - 1) / ((m : ℝ) - Real.exp (Real.log m / K)))

end PerishableInventory


