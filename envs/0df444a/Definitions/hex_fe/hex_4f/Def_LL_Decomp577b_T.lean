-- Prove2me | Definitions.hex_fe.hex_4f.Def_LL_Decomp577b_T
-- name    : LL_Decomp577b_T
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-04T22:36:37.588415+00:00
-- url     : https://prove2.me/theorems/fe4f1adb-51cc-5ecd-ac1a-8411079362c4
-- title:
--   The prime square exponential sum $T$
-- statement:
--   For natural numbers $n_1,n$ and real $\alpha$, $T(n_1,n,\alpha)=\sum\log p\;e(p^2\alpha)$ over primes $p\le n$ with $\mathrm{cutoff}(n_1,n)<p^2\le n$.

import Mathlib
import Definitions.hex_a2.hex_09.Def_LL_Decomp577b_logScale
import Definitions.hex_ff.hex_7c.Def_LL_Decomp577b_L
import Definitions.hex_1e.hex_45.Def_LL_Decomp577b_cutoff
import Definitions.hex_3f.hex_37.Def_LL_Decomp577b_e

namespace LL_Decomp577b

noncomputable section

open Finset Real

noncomputable def T (n₁ n : ℕ) (α : ℝ) : ℂ :=
  ∑ p ∈ (range (n + 1)).filter (fun p : ℕ =>
    p.Prime ∧ cutoff n₁ n < (p : ℝ) ^ 2 ∧ p ^ 2 ≤ n),
    (Real.log p : ℂ) * e (p ^ 2 * α)

end

end LL_Decomp577b


