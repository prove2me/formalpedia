-- Prove2me | Definitions.hex_55.hex_88.Def_SimpleDynMech_Market
-- name    : SimpleDynMech_Market
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:43:53.934999+00:00
-- url     : https://prove2.me/theorems/55883467-8dc1-5fdd-ba42-790b39b3ec19
-- title:
--   Multi-period market (μ, f_t, δ_t, I)
-- statement:
--   A **multi-period market** consists of $T$ periods (in Lean $t=0,\dots,T-1$), a finite measure $\mu$ (only its restriction to $[0,1]$ is used), densities $f_t\ge0$ on $[0,1]$ with $\int_{[0,1]}f_t\,d\mu=1$ (generation $t$ has value distribution $F_t(v)=\int_{[0,v]}f_t\,d\mu$ and total mass $1$; atoms are allowed), valuation discount factors $\delta_t\in(0,1]$ that are weakly decreasing in $t$ (a type-$v$ buyer values the good received in period $t$ at $\delta_t v$), and an inventory $I\ge0$. Unlimited supply is any $I\ge T$, the total mass of buyers.
-- source:
--   Correa, Cristi and Vargas Koch, The Simplicity of Optimal Dynamic Mechanisms, arXiv:2410.11738v1, Section 2, pp. 9–10

import Mathlib

namespace SimpleDynMech

/-!
# Multi-period market

Correa, Cristi and Vargas Koch, *The Simplicity of Optimal Dynamic Mechanisms*,
arXiv:2410.11738v1, Section 2 (model, p. 9) and the valuation discount factors (p. 10).
-/

open MeasureTheory Set

/-- A **multi-period market** (Correa, Cristi and Vargas Koch, The Simplicity of Optimal Dynamic
Mechanisms, arXiv:2410.11738v1, Section 2, pp. 9–10, unnumbered).

`T` periods; in period `t` a generation of non-atomic, long-lived buyers of total mass `1` arrives
with value distribution `F_t(v) = ∫_{[0,v]} f_t dμ` for one finite measure `μ` and densities
`f_t ≥ 0`; buyers of type `v` value the good received in period `t` at `δ_t · v`, with
`δ_1 ≥ … ≥ δ_T`, `δ_t ∈ (0,1]`; the seller holds inventory `I ≥ 0` at zero marginal cost.

**Formalization Note.**
* Periods are `t = 0, …, T-1` (the paper's `1, …, T` shifted by one); `f t`, `δ t` for `t ≥ T`
  are never used.
* `μ` is a finite measure on `ℝ`; every integral of the model is over `[0,1]` (`μ.restrict
  (Icc 0 1)`), so only the restriction of `μ` to `[0,1]` matters (the paper's finite measure on
  `[0,1]`). Atoms are allowed; no density with respect to Lebesgue measure is assumed.
* The market is given directly by `(μ, f)`; the paper's `F_t` is `v ↦ ∫_{[0,v]} f_t dμ` and its
  "without loss of generality" representation (p. 9) is taken as the definition.
  `f_t ≥ 0` is required on `[0,1]`, `f_t` is `μ`-integrable on `[0,1]`, and each generation has
  total mass `F_t(1) = 1` (footnote 2: a smaller mass is padded with value-0 buyers).
* `I` is a real number `≥ 0`. Unlimited supply (`I = ∞`) is represented by any `I ≥ T`: the
  total mass of buyers is `T`, so no mechanism can sell more than `T`. -/
structure Market where
  /-- Number of periods `T`. -/
  T : ℕ
  /-- The finite measure `μ` on values. -/
  μ : Measure ℝ
  /-- `μ` is finite. -/
  isFinite : IsFiniteMeasure μ
  /-- Densities `f_t` of the generations with respect to `μ`. -/
  f : ℕ → ℝ → ℝ
  f_nonneg : ∀ t < T, ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ f t v
  f_integrable : ∀ t < T, Integrable (f t) (μ.restrict (Icc (0 : ℝ) 1))
  /-- Every generation has total mass `1`. -/
  f_mass : ∀ t < T, ∫ v in Icc (0 : ℝ) 1, f t v ∂μ = 1
  /-- Valuation discount factors `δ_t`. -/
  δ : ℕ → ℝ
  δ_pos : ∀ t < T, 0 < δ t
  δ_le_one : ∀ t < T, δ t ≤ 1
  /-- `δ` is weakly decreasing over the periods. -/
  δ_antitone : ∀ s t : ℕ, s ≤ t → t < T → δ t ≤ δ s
  /-- Inventory `I`. -/
  I : ℝ
  I_nonneg : 0 ≤ I

end SimpleDynMech


