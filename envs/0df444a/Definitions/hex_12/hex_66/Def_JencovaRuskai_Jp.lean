-- Prove2me | Definitions.hex_12.hex_66.Def_JencovaRuskai_Jp
-- name    : JencovaRuskai_Jp
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:42.073738+00:00
-- url     : https://prove2.me/theorems/12669c4b-c179-57af-aaad-d3860ca0a04a
-- title:
--   The functions $g_p$ (Eq. (5)) and $J_p(K,A,B)$ (Eqs. (6)-(7))
-- statement:
--   $g_p(x)=\frac{x-x^p}{p(1-p)}$ for $p\ne1$ and $g_1(x)=x\log x$ (Eq. (5)).
--
--   For $K\in M_d$ and $A,B$ positive definite, $J_p(K,A,B)=\operatorname{Tr}\sqrt B K^*g_p(L_AR_B^{-1})(K\sqrt B)$ (Eq. (6)), which the paper evaluates as (Eq. (7))
--   $$J_p(K,A,B)=\begin{cases}\frac1{p(1-p)}\big(\operatorname{Tr}K^*AK-\operatorname{Tr}K^*A^pKB^{1-p}\big)&p\in(0,1)\cup(1,2)\\ \operatorname{Tr}KK^*A\log A-\operatorname{Tr}K^*AK\log B&p=1\\ -\frac12\big(\operatorname{Tr}K^*AK-\operatorname{Tr}AKB^{-1}K^*A\big)&p=2.\end{cases}$$
--   The explicit form (7) is the definition. For $K=I$ and positive semidefinite $A,B$ with $\ker B\subseteq\ker A$ the same formula, with $B^{1-p}$, $\log B$, $B^{-1}$ on the support of $B$ and $0\log0=0$, is the extension by continuity of Section 3.2 (p. 12).
--
--   **Formalization Note** The traces are real on these domains; the real part is taken. Matrix functions are those of `JencovaRuskai.MatrixCalculus`. The first line of (7) is used for every $p\notin\{1,2\}$; the statements only use $p\in(0,2]$.
-- source:
--   Jenčová, Ruskai, A Unified Treatment of Convexity of Relative Entropy and Related Trace Functions, with Conditions for Equality, arXiv:0903.2895v4, Eqs. (5)-(7), pp. 4-5

import Mathlib
import Definitions.hex_e3.hex_1b.Def_JencovaRuskai_MatrixCalculus

set_option autoImplicit false

/-!
# The functions `g_p` and the generalized relative entropy `J_p(K, A, B)`

Jenčová and Ruskai, arXiv:0903.2895v4, Eqs. (5)-(7), pp. 4-5.

`J_p(K, A, B)` is defined by the explicit form (7). The paper defines it for `A, B` strictly
positive (positive definite), any `K ∈ M_d` and `p ∈ (0, 2]`; every statement of the mission
that uses a general `K` assumes `A, B` positive definite. For `K = I` the paper extends
`J_p(I, A, B)` by continuity to positive semidefinite `A, B` with `ker B ⊆ ker A` (Section 3.2,
p. 12, conventions of Section 1.2): the same formula with `B^{1−p}`, `log B` and `B⁻¹` taken on
the support of `B` and `0 log 0 = 0`. The matrix functions `mpow`, `mlog`, `ginv` below are
`cfc` with exactly these conventions, so `Jp p 1 A B` is that extension on positive semidefinite
pairs (and the formula (7) on positive definite pairs).
-/

noncomputable section

namespace JencovaRuskai

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Eq. (5), p. 4: `g_p(x) = (x − x^p)/(p(1−p))` for `p ≠ 1`, `g_1(x) = x log x` (`x > 0`). -/
def gp (p x : ℝ) : ℝ :=
  if p = 1 then x * Real.log x else (x - x ^ p) / (p * (1 - p))

/-- Eq. (7), p. 5: the explicit form of
`J_p(K, A, B) = Tr √B K* g_p(L_A R_B⁻¹)(K √B)` (Eq. (6)):
* `p ∈ (0,1) ∪ (1,2)`: `(Tr K*AK − Tr K*A^p K B^{1−p}) / (p(1−p))`;
* `p = 1`: `Tr KK* A log A − Tr K*AK log B`;
* `p = 2`: `−½ (Tr K*AK − Tr AKB⁻¹K*A)`.
All traces are real for `A, B` positive definite; the real part is taken. The `p ∉ {1, 2}` line
is used for every `p ∉ {1, 2}`; the statements only use `p ∈ (0, 2]`. -/
def Jp (p : ℝ) (K A B : Matrix n n ℂ) : ℝ :=
  if p = 1 then
    (Matrix.trace (K * Kᴴ * A * mlog A)).re - (Matrix.trace (Kᴴ * A * K * mlog B)).re
  else if p = 2 then
    -(1 / 2 : ℝ) * ((Matrix.trace (Kᴴ * A * K)).re - (Matrix.trace (A * K * ginv B * Kᴴ * A)).re)
  else
    ((Matrix.trace (Kᴴ * A * K)).re - (Matrix.trace (Kᴴ * mpow A p * K * mpow B (1 - p))).re) /
      (p * (1 - p))

end JencovaRuskai


