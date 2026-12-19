-- Prove2me | Definitions.hex_d3.hex_5d.Def_InterdepComplexity_SaPCost
-- name    : InterdepComplexity_SaPCost
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T16:15:28.905569+00:00
-- url     : https://prove2.me/theorems/d35d5850-44f2-5789-a3ed-2ee4e86d5b4c
-- title:
--   Cost setting: interval ends $\mathrm{lp}_c,\mathrm{rp}_c$ and the SaP$_c$ allocation (Algorithm 3)
-- statement:
--   Interval ends and the explicit Small-as-Possible allocation for two agents in the **cost setting** (Algorithm 3, SaP$_c$), the counterpart of eq. (11). The paper omits this case "to avoid repetition".
--
--   Let $\alpha\ge1$ and let $\rho_1,\rho_2\in(0,1]$ be cost ratios. The cost constraint at profile $s$ is
--
--   $$
--   \frac{x_1(s)}{\rho_1(s)}+\frac{1-x_1(s)}{\rho_2(s)}\le\alpha .
--   $$
--
--   It confines $x_1(s)$ to $[\mathrm{lp}_c(s),\mathrm{rp}_c(s)]$ with
--
--   $$
--   \mathrm{lp}_c(s)=\frac{1/\rho_2(s)-\alpha}{1/\rho_2(s)-1}\quad(\rho_2(s)\ne1),\qquad
--   \mathrm{rp}_c(s)=\frac{\alpha-1}{1/\rho_1(s)-1}\quad(\rho_1(s)\ne1).
--   $$
--
--   When $\rho_2(s)=1$ the lower end is $-\infty$, and when $\rho_1(s)=1$ the upper end is $+\infty$. The SaP$_c$ allocation is
--
--   $$
--   x_1(s)=\max\bigl(\{0\}\cup\{\mathrm{lp}_c(c): c=s\ \text{or}\ c\prec s,\ \rho_2(c)\ne1\}\bigr),\qquad x_2=1-x_1 .
--   $$
--
--   **Formalization Note.** `lpC`, `rpC` are the finite formulas, `sapC` is $x_1$, and `sapAllocC` is the allocation rule $(x_1,1-x_1)$. Agents $1,2$ are `0, 1 : Fin 2`.
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Algorithm 3 (SaP_c, p. 24) and proof of Lemma 4.15 (cost case, by analogy with eqs. (6)-(11)), pp. 24-26 (PDF 25-27)

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_7c.hex_0c.Def_InterdepComplexity_TwoAgents

namespace InterdepComplexity

/-- Cost setting: the lower end `(1/ρ_2(s) − α)/(1/ρ_2(s) − 1)` of the interval of `x_1(s)` cut
out by the cost constraint `x_1/ρ_1 + (1 − x_1)/ρ_2 ≤ α`; meaningful when `ρ_2(s) ≠ 1`
(otherwise the end is `−∞`). -/
noncomputable def lpC {k : ℕ} (α : ℝ) (ρ : Fin 2 → Profile 2 k → ℝ) (s : Profile 2 k) : ℝ :=
  (1 / ρ 1 s - α) / (1 / ρ 1 s - 1)

/-- Cost setting: the upper end `(α − 1)/(1/ρ_1(s) − 1)` of the interval of `x_1(s)`;
meaningful when `ρ_1(s) ≠ 1` (otherwise the end is `+∞`). -/
noncomputable def rpC {k : ℕ} (α : ℝ) (ρ : Fin 2 → Profile 2 k → ℝ) (s : Profile 2 k) : ℝ :=
  (α - 1) / (1 / ρ 0 s - 1)

/-- The allocation `x_1(s) = max({0} ∪ {lp_c(c) : c = s or c ≺ s})` produced by the
Small-as-Possible algorithm SaP_c (Algorithm 3), terms with `ρ_2(c) = 1` omitted. -/
noncomputable def sapC {k : ℕ} (α : ℝ) (ρ : Fin 2 → Profile 2 k → ℝ) (σ : SignalOrders 2 k)
    (s : Profile 2 k) : ℝ :=
  ⨆ c : {c : Profile 2 k // c = s ∨ Prec σ c s},
    if ρ 1 c.1 = 1 then 0 else max 0 (lpC α ρ c.1)

/-- The two-agent allocation rule `(x_1, 1 − x_1)` of SaP_c. -/
noncomputable def sapAllocC {k : ℕ} (α : ℝ) (ρ : Fin 2 → Profile 2 k → ℝ) (σ : SignalOrders 2 k) :
    AllocRule 2 k :=
  fun i s => if i = 0 then sapC α ρ σ s else 1 - sapC α ρ σ s

end InterdepComplexity


