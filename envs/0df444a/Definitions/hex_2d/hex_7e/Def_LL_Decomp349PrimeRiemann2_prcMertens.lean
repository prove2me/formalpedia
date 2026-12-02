-- Prove2me | Definitions.hex_2d.hex_7e.Def_LL_Decomp349PrimeRiemann2_prcMertens
-- name    : LL_Decomp349PrimeRiemann2_prcMertens
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-01T21:28:31.715918+00:00
-- url     : https://prove2.me/theorems/2d7ee2c3-0926-566b-bc8b-2b54981e79b4
-- title:
--   Reciprocal prime mass with $\log p/\log N\in[a,b]$
-- statement:
--   For real $a,b$ and $N\in\mathbb N$, $\sum 1/p$ over primes $p\le N$ with $a\le\log p/\log N\le b$. Real logarithms follow the convention $\log 0=0$, so for $N\le1$ the ratio is $0$.

import Mathlib

namespace LL_Decomp349PrimeRiemann2

noncomputable section

open Real Finset Filter Set
open scoped Classical Topology

def prcMertens (a b : ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (N + 1)).filter
      (fun p : ℕ => p.Prime ∧ log (p : ℝ) / log N ∈ Icc a b),
    1 / (p : ℝ)

end

end LL_Decomp349PrimeRiemann2


