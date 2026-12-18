-- Prove2me | Definitions.hex_c5.hex_81.Def_DelegUnique_contestUtility
-- name    : DelegUnique_contestUtility
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:28.182825+00:00
-- url     : https://prove2.me/theorems/c581c548-82c3-575a-8ff5-a4a085ce6b01
-- title:
--   Two-player contests (4.6)
-- statement:
--   Two players exert efforts $a_i \in (0, \infty)$ (the interval carries the Borel $\sigma$-algebra). Given contest success functions $p_1, p_2$, prize values $v_i$ and effort costs $c_i : (0,\infty) \to \mathbb R$, the utilities are $u_i(a) = v_i p_i(a) - c_i(a_i)$ (4.6). The conditions $p_1 + p_2 = 1$ and $v_i > 0$ are hypotheses of the results; no sign, monotonicity or measurability condition on $p_i$ or $c_i$ is part of the model.
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Section 4, p. 21, (4.6)

import Mathlib

/-!
# Two-player contests (4.6)

Sandomirskiy and Wincelberg, arXiv:2602.21470v1, Section 4, p. 21, (4.6). Two players `Fin 2`
exert efforts `a_i ∈ (0, ∞)`; `p_i(a)` is player `i`'s share of the prize (contest success
function), `v_i` its value of the prize and `c_i(a_i)` its effort cost.
-/

namespace DelegUnique

/-- The effort set `(0, ∞)`, with the Borel σ-algebra of `ℝ` restricted to it. -/
abbrev Effort := Set.Ioi (0 : ℝ)

/-- A **contest** (4.6): `u_i(a) = v_i p_i(a) − c_i(a_i)`. The assumptions `p_1 + p_2 = 1` and
`v_i > 0` are hypotheses of the results that use contests; no sign or monotonicity condition on
`p_i` or `c_i` is part of the model (p. 21). -/
def contestUtility (p : Fin 2 → (Fin 2 → Effort) → ℝ) (v : Fin 2 → ℝ)
    (c : Fin 2 → Effort → ℝ) : Fin 2 → (Fin 2 → Effort) → ℝ :=
  fun i a => v i * p i a - c i (a i)

end DelegUnique


