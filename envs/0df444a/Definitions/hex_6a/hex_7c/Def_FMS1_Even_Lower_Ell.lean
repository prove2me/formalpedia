-- Prove2me | Definitions.hex_6a.hex_7c.Def_FMS1_Even_Lower_Ell
-- name    : FMS1_Even_Lower_Ell
-- status  : Definition
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:27:37.777318+00:00
-- url     : https://prove2.me/theorems/6a7c1302-561c-51c1-9809-b084931fb832
-- title:
--   The length $\ell(n,k)=\bigl((k-1)^{r-1}+5k-5-k^2\bigr)/2$ for the even-case construction
-- statement:
--   This bundle defines the path length $\ell(n,k)$ used to build the lower-bound graph $P^{\Delta}$ for even $k$.
--
--   For natural numbers $n,k$, with $r=\mathrm{rE}(n,k)=\lceil\log_{k-1}(2n+k^2-5k)\rceil$, `ellE n k` is
--   $$\ell(n,k)=\left\lfloor\frac{(k-1)^{\,r-1}+5k-5-k^2}{2}\right\rfloor,$$
--   computed in $\mathbb N$: the exponent $r-1$ uses truncated subtraction, the numerator is parsed as $\bigl(((k-1)^{r-1}+5k)-5\bigr)-k^2$ with each subtraction truncated at $0$, and the division is floor division.
--
--   According to the docstring this agrees with the paper's formula
--   $$\ell=\frac{(k-1)^{r-1}-(k-1)}{2}-F'-1,\qquad F'=\frac{k^2}{2}-3k+2,$$
--   because $-(k-1)-2F'-2=5k-5-k^2$; the natural-number form avoids $F'$, which is negative ($-2$) at $k=4$. For even $k$ and $n$ large, nothing truncates and the division is exact.
--
--   The quantity fixes the size $\ell+3$ of $P^{\Delta}$ in the even-$k$ lower bound of Theorem 1.2.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE

/-!
# Support definition `evl.ell`: `ℓ(n,k)` (main.tex (4.7)) in natural-number form

`ℓ = ((k−1)^(r−1) − (k−1))/2 − F' − 1` with `F' = k²/2 − 3k + 2` and `r = rE n k` equals
`((k−1)^(r−1) + 5k − 5 − k²)/2`, since `−(k−1) − 2F' − 2 = 5k − 5 − k²`. In ℕ this is
`((k−1)^(r−1) + 5k − 5 − k²) / 2` (truncated subtraction parses as `((b^(r−1) + 5k) − 5) − k²`);
for even `k` and `n` large (`ell_arith`) nothing truncates and the division is exact.
-/

namespace Cycbp

/-- `ℓ(n,k) = ((k−1)^(r−1) + 5k − 5 − k²)/2` with `r = rE n k`. -/
def ellE (n k : ℕ) : ℕ := ((k - 1) ^ (rE n k - 1) + 5 * k - 5 - k ^ 2) / 2

end Cycbp


