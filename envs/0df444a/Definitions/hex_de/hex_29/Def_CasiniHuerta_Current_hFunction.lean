-- Prove2me | Definitions.hex_de.hex_29.Def_CasiniHuerta_Current_hFunction
-- name    : CasiniHuerta_Current_hFunction
-- status  : Definition
-- author  : @naimengye
-- created : 2026-11-25T18:26:11.377635+00:00
-- url     : https://prove2.me/theorems/de29ef86-d714-58cf-ba76-511682534dfd
-- title:
--   The potential $H$ of Eq. (24) and the conformal constant $C_D$
-- statement:
--   1. A function $H$ is a **potential** for $C$ in dimension $D$, Eq. (24), if for every $l>0$
--   $$C(l) = (D-1)\,l^{2D-3}H'(l).$$
--   Such an $H$ is determined up to an additive constant.
--   2. For the constant value $c = C(0)$ of $C$ at a conformal point and $D\ge3$, the **conformal constant** is
--   $$C_D = \frac{C(0)}{2(D-1)(D-2)},$$
--   the constant of Eq. (28).
--
--   **Formalization Note** At $D=2$ the denominator of $C_D$ vanishes and Lean's division returns $0$; every statement using $C_D$ assumes $D\ge3$.
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), p. 5 (PDF 5), Eq. (24) and Eq. (28) with the definition of C_D

import Mathlib

namespace CasiniHuerta.Current

/-- `H` is a potential for `C` in dimension `D`, arXiv:0812.1773v2, Eq. (24), p. 5 (PDF 5):
`C(l) = (D - 1) l^{2D-3} H'(l)` for every `l > 0`. Such an `H` is determined up to an additive
constant. -/
def IsHFor (D : ℕ) (C H : ℝ → ℝ) : Prop :=
  ∀ l : ℝ, 0 < l → C l = ((D : ℝ) - 1) * l ^ (2 * D - 3) * deriv H l

/-- The conformal constant `C_D = C(0) / (2 (D - 1)(D - 2))`, arXiv:0812.1773v2, below Eq. (28),
p. 5, for the constant value `c = C(0)` of `C` at a conformal point. Meaningful for `D ≥ 3`
(at `D = 2` the denominator vanishes and Lean's division returns `0`). -/
noncomputable def conformalConst (D : ℕ) (c : ℝ) : ℝ :=
  c / (2 * ((D : ℝ) - 1) * ((D : ℝ) - 2))

end CasiniHuerta.Current


