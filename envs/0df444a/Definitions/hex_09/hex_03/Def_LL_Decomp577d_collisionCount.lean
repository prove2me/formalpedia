-- Prove2me | Definitions.hex_09.hex_03.Def_LL_Decomp577d_collisionCount
-- name    : LL_Decomp577d_collisionCount
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-04T22:31:08.817471+00:00
-- url     : https://prove2.me/theorems/09037151-fd4e-5e01-825c-6461a956ca27
-- title:
--   The nontrivial collision count
-- statement:
--   For natural numbers $n_1,n$, with $Q$ the set of ordered pairs of elements of $\mathrm{squarePrimes}(n_1,n)$, the number, as a real, of ordered pairs $i,j\in Q$ with $i_1^2+i_2^2=j_1^2+j_2^2$, $j\ne i$ and $j$ not equal to $i$ with its two entries swapped.

import Mathlib
import Definitions.hex_85.hex_f3.Def_LL_Decomp577d_logScale
import Definitions.hex_50.hex_7c.Def_LL_Decomp577d_L
import Definitions.hex_f3.hex_62.Def_LL_Decomp577d_cutoff
import Definitions.hex_2d.hex_0a.Def_LL_Decomp577d_squarePrimes
import Definitions.hex_4a.hex_a3.Def_LL_Decomp577d_pairFrequency

namespace LL_Decomp577d

noncomputable section

open Finset Real

noncomputable def collisionCount (n₁ n : ℕ) : ℝ :=
  let Q := (squarePrimes n₁ n).product (squarePrimes n₁ n)
  ∑ i ∈ Q, ∑ j ∈ Q,
    if pairFrequency i = pairFrequency j ∧ j ≠ i ∧ j ≠ i.swap then (1 : ℝ) else 0

end

end LL_Decomp577d


