-- Prove2me | Definitions.hex_7f.hex_20.Def_NetworkEquilibriumCLS_LinearNash_CutBias
-- name    : NetworkEquilibriumCLS_LinearNash_CutBias
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:42:00.108819+00:00
-- url     : https://prove2.me/theorems/7f20581f-4c62-5ab9-9183-492dc398b90a
-- title:
--   Symmetric edge weight of a Max-Cut instance
-- statement:
--   Let $w$ be the weight matrix of a Max-Cut instance on vertices $\{0,\dots,n-1\}$. As in `cutValue`, only the entries $w_{qr}$ with $q<r$ are read, and they give the weight of the edge $\{q,r\}$. The **symmetric weight** is
--
--   $$W_{qr} = \begin{cases} w_{qr} & q<r,\\ w_{rq} & r<q,\\ 0 & q=r.\end{cases}$$
--
--   It is the total weight of the edge between $q$ and $r$ seen from either endpoint. It is the basic quantity in bias and dominance arguments for local optima of Max-Cut and Node-Max-Cut, where the *bias* that a vertex $q$ experiences from a set $V'$ of its neighbours is the difference between the weight of its neighbours in $V'$ on side $1$ and those on side $0$.
-- source:
--   Fotakis, Kandiros, Lianeas, Mouzakis, Patsilinakos, Skoulakis, Node-Max-Cut and the Complexity of Equilibrium in Linear Weighted Congestion Games, arXiv:1911.08704v2, Appendix C.1, p.27 (Definition (Bias))

import Mathlib
import Definitions.hex_84.hex_8a.Def_NetworkEquilibriumCLS_LinearNash_LocalMaxCut

namespace NetworkEquilibriumCLS.LinearNash

/-- The symmetric weight between `q` and `r` in a Max-Cut instance whose edge weights are
stored in the upper triangle of `w` (as `cutValue` reads them): `w q r` if `q < r`,
`w r q` if `r < q`, and `0` on the diagonal. -/
def symW {n : ℕ} (w : Fin n → Fin n → ℕ) (q r : Fin n) : ℕ :=
  if q < r then w q r else if r < q then w r q else 0

end NetworkEquilibriumCLS.LinearNash


