-- Prove2me | Definitions.hex_13.hex_36.Def_LL_Decomp349PrimeRiemann2_prcClosed
-- name    : LL_Decomp349PrimeRiemann2_prcClosed
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-01T21:28:42.062162+00:00
-- url     : https://prove2.me/theorems/13363a0b-da7e-508a-b1a7-c5cd1928f64c
-- title:
--   Closed region of prime pairs
-- statement:
--   For real $a,b$, functions $lo,hi:\mathbb R\to\mathbb R$ and $N\in\mathbb N$, the finite set of pairs $(p,q)$ of primes with $p,q\le N$, $t=\log p/\log N\in[a,b]$ and $\log q/\log N\in[lo(t),hi(t)]$.

import Mathlib

namespace LL_Decomp349PrimeRiemann2

noncomputable section

open Real Finset Filter Set
open scoped Classical Topology

def prcClosed (a b : ℝ) (lo hi : ℝ → ℝ) (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun q =>
    q.1.Prime ∧ q.2.Prime ∧
      log (q.1 : ℝ) / log N ∈ Icc a b ∧
      log (q.2 : ℝ) / log N ∈ Icc (lo (log (q.1 : ℝ) / log N)) (hi (log (q.1 : ℝ) / log N))

end

end LL_Decomp349PrimeRiemann2


