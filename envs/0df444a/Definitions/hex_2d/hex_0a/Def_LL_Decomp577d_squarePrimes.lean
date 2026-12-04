-- Prove2me | Definitions.hex_2d.hex_0a.Def_LL_Decomp577d_squarePrimes
-- name    : LL_Decomp577d_squarePrimes
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-04T22:30:29.534216+00:00
-- url     : https://prove2.me/theorems/2d0af7e9-890e-5da2-a2cf-7c9c69ab9ab3
-- title:
--   Primes $p$ with $n L(n_1)^{-9}<p^2\le n$
-- statement:
--   For natural numbers $n_1,n$, the finite set of primes $p\le n$ with $\mathrm{cutoff}(n_1,n)<p^2$ and $p^2\le n$.

import Mathlib
import Definitions.hex_85.hex_f3.Def_LL_Decomp577d_logScale
import Definitions.hex_50.hex_7c.Def_LL_Decomp577d_L
import Definitions.hex_f3.hex_62.Def_LL_Decomp577d_cutoff

namespace LL_Decomp577d

noncomputable section

open Finset Real

noncomputable def squarePrimes (n₁ n : ℕ) : Finset ℕ :=
  (range (n + 1)).filter (fun p : ℕ =>
    p.Prime ∧ cutoff n₁ n < (p : ℝ) ^ 2 ∧ p ^ 2 ≤ n)

end

end LL_Decomp577d


