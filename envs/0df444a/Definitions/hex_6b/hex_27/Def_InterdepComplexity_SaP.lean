-- Prove2me | Definitions.hex_6b.hex_27.Def_InterdepComplexity_SaP
-- name    : InterdepComplexity_SaP
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T16:10:10.356568+00:00
-- url     : https://prove2.me/theorems/6b2776d6-f291-5680-b6e1-88ce4e640280
-- title:
--   Interval ends lp, rp (eqs. (6)–(7), corrected) and the SaP allocation of eq. (11)
-- statement:
--   Interval endpoints and the explicit Small-as-Possible allocation for two agents (value setting), from the proof of Lemma 4.15.
--
--   Let $\alpha\ge1$ and let $\rho_1,\rho_2$ be the ratios of the two agents. Constraint (4b),
--
--   $$
--   x_1(s)\rho_1(s)+(1-x_1(s))\rho_2(s)\ge 1/\alpha,
--   $$
--
--   confines $x_1(s)$ to an interval $[\mathrm{lp}(s),\mathrm{rp}(s)]$ with
--
--   $$
--   \mathrm{lp}(s)=\frac{1/\alpha-\rho_2(s)}{1-\rho_2(s)}\quad(\rho_2(s)\ne1),\qquad
--   \mathrm{rp}(s)=\frac{1-1/\alpha}{1-\rho_1(s)}\quad(\rho_1(s)\ne1).
--   $$
--
--   When $\rho_2(s)=1$ the lower end is $-\infty$, and when $\rho_1(s)=1$ the upper end is $+\infty$.
--
--   The SaP allocation of eq. (11) is
--
--   $$
--   x_1(s)=\max\bigl(\{0\}\cup\{\mathrm{lp}(c): c=s \text{ or } c\prec s\}\bigr),\qquad x_2(s)=1-x_1(s),
--   $$
--
--   where the terms with $\rho_2(c)=1$ (end $-\infty$) are omitted.
--
--   **Formalization Note.** `lpV` and `rpV` are the finite formulas above. The paper prints eqs. (6) and (7) with $\rho_1$ and $\rho_2$ exchanged; the formulas here are the ones that constraint (4b) actually gives, and the ones that make eq. (9) equivalent to $f(\rho_2(s),\rho_1(s'))\ge1/\alpha$ (see `equations_6_9`). `sapV` is $x_1$ and `sapAlloc` the allocation rule $(x_1,1-x_1)$. Agents $1,2$ are `0, 1 : Fin 2`.
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, proof of Lemma 4.15, eqs. (6), (7), (11) and Algorithm 2, pp. 24-26 (PDF 25-27)

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_7c.hex_0c.Def_InterdepComplexity_TwoAgents

namespace InterdepComplexity

/-- Eq. (6), corrected: the lower end `(1/α − ρ_2(s))/(1 − ρ_2(s))` of the interval of `x_1(s)`
cut out by constraint (4b); it is meaningful when `ρ_2(s) ≠ 1` (otherwise the end is `−∞`). -/
noncomputable def lpV {k : ℕ} (α : ℝ) (ρ : Fin 2 → Profile 2 k → ℝ) (s : Profile 2 k) : ℝ :=
  (1 / α - ρ 1 s) / (1 - ρ 1 s)

/-- Eq. (7), corrected: the upper end `(1 − 1/α)/(1 − ρ_1(s))` of the interval of `x_1(s)`
cut out by constraint (4b); it is meaningful when `ρ_1(s) ≠ 1` (otherwise the end is `+∞`). -/
noncomputable def rpV {k : ℕ} (α : ℝ) (ρ : Fin 2 → Profile 2 k → ℝ) (s : Profile 2 k) : ℝ :=
  (1 - 1 / α) / (1 - ρ 0 s)

/-- Eq. (11): the allocation `x_1(s) = max({0} ∪ {lp(c) : c = s or c ≺ s})` produced by the
Small-as-Possible algorithm SaP_v (Algorithm 2), where `lp(c) = −∞` when `ρ_2(c) = 1`. -/
noncomputable def sapV {k : ℕ} (α : ℝ) (ρ : Fin 2 → Profile 2 k → ℝ) (σ : SignalOrders 2 k)
    (s : Profile 2 k) : ℝ :=
  ⨆ c : {c : Profile 2 k // c = s ∨ Prec σ c s},
    if ρ 1 c.1 = 1 then 0 else max 0 (lpV α ρ c.1)

/-- The two-agent allocation rule `(x_1, 1 − x_1)` of eq. (11). -/
noncomputable def sapAlloc {k : ℕ} (α : ℝ) (ρ : Fin 2 → Profile 2 k → ℝ) (σ : SignalOrders 2 k) :
    AllocRule 2 k :=
  fun i s => if i = 0 then sapV α ρ σ s else 1 - sapV α ρ σ s

end InterdepComplexity


