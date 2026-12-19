-- Prove2me | Definitions.hex_e8.hex_b0.Def_InterdepComplexity_ZaP
-- name    : InterdepComplexity_ZaP
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T16:18:31.047646+00:00
-- url     : https://prove2.me/theorems/e8b0bc5c-495c-5041-b650-b815473c41fe
-- title:
--   The ZaP allocation of Algorithm 1 in closed form
-- statement:
--   The output of the Zero-as-Possible algorithm ZaP (Algorithm 1), in closed form, for two agents.
--
--   Algorithm 1 processes the strongly connected components $C^{sc}_1,\dots,C^{sc}_{m(v)}$ of the constraint graph in topological order. It sets $x_1(C^{sc}_{j'})=1$ when some profile of the component has $\rho_2<1/\alpha$, or when a predecessor component already has $x_1=1$; otherwise it sets $x_1(C^{sc}_{j'})=0$. Unwinding the recursion, the output is
--
--   $$
--   x_1(s)=\begin{cases}1&\text{if } \rho_2(c)<1/\alpha \text{ for some } c \text{ with } c=s \text{ or } c\prec s,\\ 0&\text{otherwise,}\end{cases}\qquad x_2(s)=1-x_1(s).
--   $$
--
--   **Formalization Note.** `zapV` is $x_1$ and `zapAlloc` the deterministic allocation rule $(x_1,1-x_1)$; agents $1,2$ are `0, 1 : Fin 2`.
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Algorithm 1 (ZaP), p. 23 (PDF 24)

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_7c.hex_0c.Def_InterdepComplexity_TwoAgents

namespace InterdepComplexity

open Classical in
/-- The output of the Zero-as-Possible algorithm ZaP (Algorithm 1) in closed form:
`x_1(s) = 1` exactly when some profile `c` with `c = s` or `c ≺ s` has `ρ_2(c) < 1/α`, and
`x_1(s) = 0` otherwise. -/
noncomputable def zapV {k : ℕ} (α : ℝ) (ρ : Fin 2 → Profile 2 k → ℝ) (σ : SignalOrders 2 k)
    (s : Profile 2 k) : ℝ :=
  if ∃ c, (c = s ∨ Prec σ c s) ∧ ρ 1 c < 1 / α then 1 else 0

/-- The deterministic two-agent allocation rule `(x_1, 1 − x_1)` of ZaP. -/
noncomputable def zapAlloc {k : ℕ} (α : ℝ) (ρ : Fin 2 → Profile 2 k → ℝ) (σ : SignalOrders 2 k) :
    AllocRule 2 k :=
  fun i s => if i = 0 then zapV α ρ σ s else 1 - zapV α ρ σ s

end InterdepComplexity


