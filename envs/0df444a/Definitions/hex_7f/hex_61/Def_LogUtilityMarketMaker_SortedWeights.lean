-- Prove2me | Definitions.hex_7f.hex_61.Def_LogUtilityMarketMaker_SortedWeights
-- name    : LogUtilityMarketMaker_SortedWeights
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:29:12.204683+00:00
-- url     : https://prove2.me/theorems/7f6156d2-d871-5e47-b685-ef893994cfb5
-- title:
--   Bin weights $b_i=w(\omega_{2^i})$ of sorted positive weights (Appendix A)
-- statement:
--   Let $w$ be positive weights on a set of $2^n$ outcomes and $\omega_1,\dots,\omega_{2^n}$ an ordering with $w(\omega_j)\ge w(\omega_{j+1})$. Then $b_i=w(\omega_{2^i})$ for $i=0,\dots,n$, the weight of the $2^i$-th heaviest outcome, so $b_0\ge b_1\ge\dots\ge b_n>0$.
--
--   **Formalization Note.** The ordering is an equivalence $e:\{0,\dots,2^n-1\}\simeq\Omega$ (zero-based, $\omega_j=e(j-1)$), so $b_i=w(e(2^i-1))$. The index is clamped at $2^n-1$ to make $b$ total; the clamp is inactive for $i\le n$, the only indices used.
-- source:
--   Papireddygari, Wang, Waggoner and Pennock, Efficiency of Constant Log Utility Market Makers, arXiv:2510.12952v1, Appendix A (PDF p. 9)

import Mathlib

namespace LogUtilityMarketMaker

/-! # Sorted weights and the bin weights `b_i` (Appendix A)

arXiv:2510.12952v1, Appendix A (PDF p. 9): positive weights `w` on an outcome set of size `2ⁿ`,
an ordering `ω₁, …, ω_{2ⁿ}` with `w(ω_j) ≥ w(ω_{j+1})`, and `b_i = w(ω_{2^i})` for `i = 0, …, n`
(the printed `b_i = w(2^i)`: the weight of the `2^i`-th heaviest outcome).

The ordering is an equivalence `e : Fin (2ⁿ) ≃ Ω`, zero-based: the paper's `ω_j` is `e (j − 1)`,
so `b_i = w (e (2^i − 1))`. -/

/-- `b_i = w(ω_{2^i})` for `i ≤ n`. The index is clamped at `2ⁿ − 1` so that the function is total;
the clamp is inactive for `i ≤ n`, the only indices used. -/
noncomputable def binWeight {Ω : Type*} {n : ℕ} (w : Ω → ℝ) (e : Fin (2 ^ n) ≃ Ω) (i : ℕ) : ℝ :=
  w (e ⟨min (2 ^ i - 1) (2 ^ n - 1), by have h := Nat.one_le_two_pow (n := n); omega⟩)

end LogUtilityMarketMaker


