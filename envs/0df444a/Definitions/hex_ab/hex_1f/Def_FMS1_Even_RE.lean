-- Prove2me | Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE
-- name    : FMS1_Even_RE
-- status  : Definition
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:26:27.140702+00:00
-- url     : https://prove2.me/theorems/ab1fcf7f-3ced-5388-ada7-ebefb96d13a4
-- title:
--   The even-case exponent $r(n,k)=\lceil\log_{k-1}(2n+k^2-5k)\rceil$
-- statement:
--   This bundle defines the value appearing in Theorem 1.2 for even $k$.
--
--   For natural numbers $n,k$, `rE n k` is
--   $$\mathrm{rE}(n,k)=\operatorname{clog}_{k-1}\bigl(2n+k^2-5k\bigr),$$
--   Mathlib's `Nat.clog`, the least $\rho\in\mathbb N$ with $2n+k^2-5k\le (k-1)^{\rho}$. For $k\ge3$ and a positive argument this equals $\lceil\log_{k-1}(2n+k^2-5k)\rceil$.
--
--   Conventions: the argument is computed in $\mathbb N$ as $(2n+k^2)-5k$ with truncated subtraction. For $k\ge5$ it never truncates since $k^2\ge5k$. For $k=4$ it truncates only at $n\in\{0,1\}$ (true values $-4$ and $-2$), where the argument becomes $0$ and $\mathrm{rE}=\operatorname{clog}_3 0=0$. Hence for $k\ge4$ and $n\ge2$ the natural-number argument equals the integer $2n+k^2-5k$. For example, for $k=4$ the values for $n=0,1,2,\dots$ are $0,0,0,1,2,2,2,3,\dots$.
--
--   `rE` is the even-$k$ value $\lceil\log_{k-1}(2n+k^2-5k)\rceil$ in Theorem 1.2 and enters the even-case lower-bound construction through the length $\ell(n,k)$.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Support definition `ev.re`: the even exponent `rE n k = ⌈log_{k−1}(2n + k² − 5k)⌉`

`rE n k := Nat.clog (k - 1) (2 * n + k ^ 2 - 5 * k)`, with ℕ-subtraction parsed as
`(2 * n + k ^ 2) - 5 * k`. For `k ≥ 5` the subtraction never truncates (`k² ≥ 5k`); for `k = 4` it
truncates only at `n ∈ {0, 1}` (true values −4, −2), where `rE` is `Nat.clog 3 0 = 0`.
So for `4 ≤ k` and `2 ≤ n` the ℕ argument equals the integer `2n + k² − 5k` (`rE_arg_cast`).
Values: `k = 4`: `rE n 4 = 0, 0, 0, 1, 2, 2, 2, 3, …` for `n = 0, 1, 2, …`.
-/

namespace Cycbp

/-- The even exponent r(n,k) = ⌈log_{k−1}(2n + k² − 5k)⌉, as `Nat.clog`. -/
def rE (n k : ℕ) : ℕ := Nat.clog (k - 1) (2 * n + k ^ 2 - 5 * k)

end Cycbp


