-- Prove2me | Definitions.hex_e2.hex_c0.Def_InfoCausalityGW_Examples
-- name    : InfoCausalityGW_Examples
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:09.739292+00:00
-- url     : https://prove2.me/theorems/e2c04447-2cba-5148-aa0c-e2754323ae2e
-- title:
--   The functional I_mm22 (38)-(39), the behaviours P_m (40), P_λ (54), P* = P_{1/5} (59) and S(3,2) = conv(L ∪ {P*}) (65)
-- statement:
--   1. $(m,m,2,2)$ scenario, inputs labelled $1,\dots,m$ (`Fin m` index $i$ is label $i+1$), outputs $0,1$: $I_{mm22}(P)=\sum_{x,y=1}^mM_{xy}p_{xy}-\sum_{y=1}^m(m-y)p^B_y-p^A_1$ (38) with $M_{xy}=1$ if $x+y\le m+1$, $-1$ if $x+y=m+2$, $0$ if $x+y\ge m+3$ (39), $p_{xy}=p(0,0|x,y)$, $p^B_y=p_B(0|y)$, $p^A_1=p_A(0|1)$.
--   2. $P_m$ (40): rows $(p(00),p(01),p(10),p(11))=(0,\frac{m-1}m,\frac1m,0)$ if $x+y=m+2$, else $(\frac1m,\frac{m-2}m,0,\frac1m)$.
--   3. $P_\lambda$ (54) on $(3,3,2,2)$, labels from $0$, $q=(3+\lambda)/12$: rows $xy\in\{00,01,10,11\}$: $(q,0,1-2q,q)$; $02$: $(0,q,\frac12,\frac12-q)$; $12$: $(q,0,\frac12-q,\frac12)$; $20$: $(\frac12-q,q,\frac12,0)$; $21$: $(\frac12,0,\frac12-q,q)$; $22$: $(\frac14,\frac14,\frac14,\frac14)$.
--   4. $P^*=P_{1/5}$ and $S(3,2)=\operatorname{conv}(L(3,2)\cup\{P^*\})$.
--
--   **Formalization Note** For $m=0$ (no first input) $p^A_1$ is read as $0$; the mission uses $m\ge2$ only.
-- source:
--   arXiv:2610.06604v1, Eqs. (38)-(40), p. 8; Eq. (54), p. 9; Eq. (59), p. 10; Eq. (65), p. 11

import Mathlib
import Definitions.hex_e8.hex_60.Def_InfoCausalityGW_Behavior

/-!
# The functional `I_mm22`, the behaviours `P_m`, `P_λ`, `P*` and the set `S(3,2)`

Pompili and Weilenmann, arXiv:2610.06604v1, Eqs. (38)–(40) (p. 8), Eq. (A14) (p. 16),
Eq. (54) (p. 9), Eq. (59) (p. 10), Eq. (65) (p. 11).

Section IV labels the inputs of the `(m, m, 2, 2)` scenario `1, …, m`: the input `x : Fin m` is
the paper's `x.val + 1`. Outputs are `0, 1` (`Fin 2`). Sections V–VI label inputs and outputs
from `0`, as `Fin 3` and `Fin 2` do.
-/

namespace InfoCausalityGW

open scoped BigOperators

noncomputable section

/-- The coefficient `M_xy` of (39) for the paper's labels `x, y ∈ {1, …, m}`:
`1` if `x + y ≤ m + 1`, `−1` if `x + y = m + 2`, `0` if `x + y ≥ m + 3`. -/
def coeffM (m x y : ℕ) : ℝ :=
  if x + y ≤ m + 1 then 1 else if x + y = m + 2 then -1 else 0

/-- The Collins–Gisin functional (38) on the `(m, m, 2, 2)` scenario:
`I_mm22(P) = ∑_{x,y=1}^m M_xy p_xy − ∑_{y=1}^m (m − y) p^B_y − p^A_1`, with
`p_xy = p(0, 0 | x, y)`, `p^B_y = pB(0 | y)`, `p^A_1 = pA(0 | 1)` (paper labels `x, y ∈ {1..m}`;
`Fin m` index `i` is label `i + 1`; for `m = 0` the term `p^A_1` is read as `0`). -/
def Imm22 (m : ℕ) (P : Behavior (Fin m) (Fin m) (Fin 2) (Fin 2)) : ℝ :=
  (∑ x : Fin m, ∑ y : Fin m, coeffM m (x.val + 1) (y.val + 1) * P 0 0 x y)
    - (∑ y : Fin m, ((m : ℝ) - (y.val + 1)) * margB P 0 y)
    - (if h : 0 < m then margA P 0 ⟨0, h⟩ else 0)

/-- The behaviour `P_m` of (40) (labels `x, y ∈ {1..m}`): if `x + y = m + 2` then
`(p(00), p(01), p(10), p(11)) = (0, (m−1)/m, 1/m, 0)`, otherwise
`(1/m, (m−2)/m, 0, 1/m)`. -/
def Pm (m : ℕ) : Behavior (Fin m) (Fin m) (Fin 2) (Fin 2) :=
  fun a b x y =>
    if (x.val + 1) + (y.val + 1) = m + 2 then
      (if a = 0 ∧ b = 0 then 0 else if a = 0 ∧ b = 1 then ((m : ℝ) - 1) / m
        else if a = 1 ∧ b = 0 then 1 / (m : ℝ) else 0)
    else
      (if a = 0 ∧ b = 0 then 1 / (m : ℝ) else if a = 0 ∧ b = 1 then ((m : ℝ) - 2) / m
        else if a = 1 ∧ b = 0 then 0 else 1 / (m : ℝ))

/-- A row `(p(00), p(01), p(10), p(11))` of a binary-output table. -/
def row4 (p00 p01 p10 p11 : ℝ) (a b : Fin 2) : ℝ :=
  if a = 0 then (if b = 0 then p00 else p01) else (if b = 0 then p10 else p11)

/-- The family `P_λ` of (54) in the `(3, 3, 2, 2)` scenario (inputs and outputs labelled from `0`),
with `q = (3 + λ)/12`. Rows `(p(00), p(01), p(10), p(11))`:
`xy ∈ {00, 01, 10, 11}`: `(q, 0, 1 − 2q, q)`; `02`: `(0, q, 1/2, 1/2 − q)`;
`12`: `(q, 0, 1/2 − q, 1/2)`; `20`: `(1/2 − q, q, 1/2, 0)`; `21`: `(1/2, 0, 1/2 − q, q)`;
`22`: `(1/4, 1/4, 1/4, 1/4)`. -/
def Plam (lam : ℝ) : Behavior (Fin 3) (Fin 3) (Fin 2) (Fin 2) :=
  let q : ℝ := (3 + lam) / 12
  fun a b x y =>
    if x ≠ 2 ∧ y ≠ 2 then row4 q 0 (1 - 2 * q) q a b
    else if x = 0 ∧ y = 2 then row4 0 q (1 / 2) (1 / 2 - q) a b
    else if x = 1 ∧ y = 2 then row4 q 0 (1 / 2 - q) (1 / 2) a b
    else if x = 2 ∧ y = 0 then row4 (1 / 2 - q) q (1 / 2) 0 a b
    else if x = 2 ∧ y = 1 then row4 (1 / 2) 0 (1 / 2 - q) q a b
    else row4 (1 / 4) (1 / 4) (1 / 4) (1 / 4) a b

/-- `P* := P_{1/5}` (Eq. (59)). -/
def Pstar : Behavior (Fin 3) (Fin 3) (Fin 2) (Fin 2) := Plam (1 / 5)

/-- `S(3,2) := conv(L(3,2) ∪ {P*})` (Eq. (65)). -/
def S32 : Set (Behavior (Fin 3) (Fin 3) (Fin 2) (Fin 2)) :=
  convexHull ℝ (LocalSet ∪ {Pstar})

end

end InfoCausalityGW


