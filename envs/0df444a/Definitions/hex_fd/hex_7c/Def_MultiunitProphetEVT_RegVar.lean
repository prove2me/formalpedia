-- Prove2me | Definitions.hex_fd.hex_7c.Def_MultiunitProphetEVT_RegVar
-- name    : MultiunitProphetEVT_RegVar
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:48:31.673973+00:00
-- url     : https://prove2.me/theorems/fd7cd401-d038-5044-ad10-337adae4a4d4
-- title:
--   Regular variation $RV_\gamma$ (Definition 6.1)
-- statement:
--   A measurable $f:(0,\infty)\to(0,\infty)$ is regularly varying with index $\gamma\in\mathbb R$, $f\in RV_\gamma$, if $f(ct)/f(t)\to c^\gamma$ as $t\to\infty$ for every $c>0$.
--
--   **Formalization Note** $f$ is a function $\mathbb R\to\mathbb R$, measurable and positive on $(0,\infty)$; its values on $(-\infty,0]$ play no role.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Definition 6.1, p. 12

import Mathlib

namespace MultiunitProphetEVT

/-!
# Regular variation (Definition 6.1)

Kong and Murthy, *Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics*,
arXiv:2602.18756v2, Definition 6.1, p. 12 (PDF 12).

**Formalization Note.** The paper's `f : (0, ∞) → (0, ∞)` is a function `f : ℝ → ℝ` whose values
on `(0, ∞)` are positive and whose restriction to `(0, ∞)` is measurable; its values on
`(−∞, 0]` play no role. `f ∈ RV_γ` iff `f(ct)/f(t) → c^γ` as `t → ∞` for every `c > 0`.
-/

open Filter Set

/-- `f ∈ RV_γ` (Definition 6.1, p. 12): `f` is measurable and positive on `(0, ∞)` and
`f(ct)/f(t) → c^γ` as `t → ∞` for every `c > 0`. -/
def IsRegVar (f : ℝ → ℝ) (γ : ℝ) : Prop :=
  Measurable (fun t : Ioi (0 : ℝ) => f t) ∧ (∀ t : ℝ, 0 < t → 0 < f t) ∧
    ∀ c : ℝ, 0 < c → Tendsto (fun t : ℝ => f (c * t) / f t) atTop (nhds (c ^ γ))

end MultiunitProphetEVT


