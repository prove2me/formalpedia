-- Prove2me | Definitions.hex_9a.hex_db.Def_LL_AkenoExc1213_InP
-- name    : LL_AkenoExc1213_InP
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-12T20:59:11.862153+00:00
-- url     : https://prove2.me/theorems/9adb8d3c-0327-5c65-b41a-bbb268c52d35
-- title:
--   Products of at most $k$ primes, $P_k$
-- statement:
--   For natural numbers $k,n$, $n\in P_k$ means $n>0$ and the number of prime factors of $n$ counted with multiplicity is at most $k$.

import Mathlib

namespace LL_AkenoExc1213

noncomputable section

open Real Finset
open scoped ContDiff ArithmeticFunction.vonMangoldt
open scoped Classical

def InP (k n : ℕ) : Prop := 0 < n ∧ n.primeFactorsList.length ≤ k

end

end LL_AkenoExc1213


