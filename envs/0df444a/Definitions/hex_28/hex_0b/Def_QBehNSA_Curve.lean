-- Prove2me | Definitions.hex_28.hex_0b.Def_QBehNSA_Curve
-- name    : QBehNSA_Curve
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:12:49.713226+00:00
-- url     : https://prove2.me/theorems/280b5b8c-f39a-57c7-b5ff-0a9880d447db
-- title:
--   The quadratic curve $p_\alpha$ (Eq. (3), (S13)) and $F(p,\alpha)$ (Eq. (S11))
-- statement:
--   For every real $\alpha$, the behavior $p_\alpha\in\mathbb R^{64}$ has, in output order $(11,10,01,00)$,
--
--   $$
--   p_\alpha(\cdot\mid i,i)=\Big(\frac\alpha4,0,0,1-\frac\alpha4\Big),\qquad
--   p_\alpha(\cdot\mid i,j)=\Big(\frac{\alpha(\alpha-1)}{12},\frac{\alpha(4-\alpha)}{12},\frac{\alpha(4-\alpha)}{12},\frac{(3-\alpha)(4-\alpha)}{12}\Big)\quad(i\ne j).
--   $$
--
--   For a four-input binary behavior $p$ and $\alpha\in\mathbb R$,
--
--   $$
--   F(p,\alpha)=\sum_{i,j=1}^4p(1,1\mid i,j)-2\alpha\sum_{i=1}^4p(1,1\mid i,i)+\alpha^2 .
--   $$
--
--   $p_2$ is the classical endpoint of the curve.
-- source:
--   Gao, Ji, Liu, Quantum Behaviors Are Not Semialgebraic, arXiv:2609.18865v1, Eqs. (2)-(3), p. 2; Eq. (S13), p. 9; Eq. (S11), p. 8

import Mathlib
import Definitions.hex_38.hex_ef.Def_QBehNSA_Models

namespace QBehNSA

/-!
# The quadratic curve `p_α` and the functional `F(p, α)`

Gao, Ji, Liu, *Quantum Behaviors Are Not Semialgebraic*, arXiv:2609.18865v1, Eqs. (2)–(3), p. 2;
table (S13), p. 9; Eq. (S11), p. 8.

For every real `α`, with `u = α/4` and `v = α(α − 1)/12`, in output order `(11, 10, 01, 00)`:

* equal inputs: `p_α(·|i,i) = (α/4, 0, 0, 1 − α/4)`;
* distinct inputs: `p_α(·|i,j) = (α(α−1)/12, α(4−α)/12, α(4−α)/12, (3−α)(4−α)/12)`,
  which is `(v, u − v, u − v, 1 − 2u + v)`.

Inputs `1, …, 4` are `Fin 4`, outputs `0, 1` are `Fin 2`. `p_2` is the classical endpoint.

`F(p, α) = Σ_{i,j} p(1,1|i,j) − 2α Σ_i p(1,1|i,i) + α²` (Eq. (S11)).
-/

/-- The quadratic curve `p_α ∈ ℝ⁶⁴` of arXiv:2609.18865v1, Eq. (3), p. 2 and table (S13),
p. 9, defined for every real `α`. -/
noncomputable def curve (α : ℝ) : Behavior (Fin 4) (Fin 4) 2 2 := fun x =>
  if x.2.2.1 = x.2.2.2 then
    (if x.1 = 1 ∧ x.2.1 = 1 then α / 4
     else if x.1 = 0 ∧ x.2.1 = 0 then 1 - α / 4
     else 0)
  else
    (if x.1 = 1 ∧ x.2.1 = 1 then α * (α - 1) / 12
     else if x.1 = 0 ∧ x.2.1 = 0 then (3 - α) * (4 - α) / 12
     else α * (4 - α) / 12)

/-- `F(p, α) = Σ_{i,j=1}^4 p(1,1|i,j) − 2α Σ_{i=1}^4 p(1,1|i,i) + α²`
(arXiv:2609.18865v1, Eq. (S11), p. 8). -/
def Ffun (p : Behavior (Fin 4) (Fin 4) 2 2) (α : ℝ) : ℝ :=
  ∑ i, ∑ j, p (1, 1, i, j) - 2 * α * ∑ i, p (1, 1, i, i) + α ^ 2

end QBehNSA


