-- Prove2me | Definitions.hex_cc.hex_d1.Def_CasiniHuerta_Current_cFunction
-- name    : CasiniHuerta_Current_cFunction
-- status  : Definition
-- author  : @naimengye
-- created : 2026-11-25T18:26:13.697819+00:00
-- url     : https://prove2.me/theorems/ccd1961f-359b-46f1-8167-d1618f3f91c2
-- title:
--   The function $C = G - F$, the conservation equation (16) and $F, G$ in terms of $C$
-- statement:
--   For $F, G:(0,\infty)\to\mathbb R$ and a space-time dimension $D$:
--
--   1. $C(l) = G(l) - F(l)$, Eq. (19).
--   2. $F, G$ satisfy the **conservation equation** (16) if for every $l>0$
--   $$(G-F)'(l) = -\frac{(D-1)\,(2F(l) - G(l))}{l}.$$
--   3. For a function $C$, the functions of Eqs. (22)–(23) are
--   $$F = -\frac{l\,C'}{D-1} + C, \qquad G = -\frac{l\,C'}{D-1} + 2C.$$
--
--   These are the objects of the paper's renormalization-group discussion: (16) is the conservation of the bi-current (15), and (22)–(23) express $F$ and $G$ through the single function $C$.
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), p. 4 (PDF 4), Eq. (16); p. 5 (PDF 5), Eqs. (19), (22), (23)

import Mathlib

namespace CasiniHuerta.Current

/-- The dimensionless function `C(l) = G(l) - F(l)`, arXiv:0812.1773v2, Eq. (19), p. 5 (PDF 5). -/
def cFunction (F G : ℝ → ℝ) : ℝ → ℝ := fun l => G l - F l

/-- The conservation equation, arXiv:0812.1773v2, Eq. (16), p. 4 (PDF 4):
`(G - F)'(l) = -(D - 1) (2F(l) - G(l)) / l` for every `l > 0`. -/
def ConservationODE (D : ℕ) (F G : ℝ → ℝ) : Prop :=
  ∀ l : ℝ, 0 < l → deriv (cFunction F G) l = -((D : ℝ) - 1) * (2 * F l - G l) / l

/-- `F` in terms of `C`, arXiv:0812.1773v2, Eq. (22), p. 5: `F = -(D-1)⁻¹ l C' + C`. -/
noncomputable def fOfC (D : ℕ) (C : ℝ → ℝ) : ℝ → ℝ :=
  fun l => -((D : ℝ) - 1)⁻¹ * l * deriv C l + C l

/-- `G` in terms of `C`, arXiv:0812.1773v2, Eq. (23), p. 5: `G = -(D-1)⁻¹ l C' + 2C`. -/
noncomputable def gOfC (D : ℕ) (C : ℝ → ℝ) : ℝ → ℝ :=
  fun l => -((D : ℝ) - 1)⁻¹ * l * deriv C l + 2 * C l

end CasiniHuerta.Current


