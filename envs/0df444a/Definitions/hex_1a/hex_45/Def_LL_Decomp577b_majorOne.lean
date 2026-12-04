-- Prove2me | Definitions.hex_1a.hex_45.Def_LL_Decomp577b_majorOne
-- name    : LL_Decomp577b_majorOne
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-04T22:37:43.371367+00:00
-- url     : https://prove2.me/theorems/1a453a5e-1ce4-5de4-9268-7dd45151495f
-- title:
--   The major arcs modulo one
-- statement:
--   For natural numbers $n_1,n$, the set of reals $\alpha$ for which there are naturals $q,a$ with $1\le q\le P(n)$, $a<q$, $\gcd(a,q)=1$, and an integer $z$ with $|\alpha-a/q-z|\le1/\bigl(q\,Q(n_1,n)\bigr)$.

import Mathlib
import Definitions.hex_a2.hex_09.Def_LL_Decomp577b_logScale
import Definitions.hex_ff.hex_7c.Def_LL_Decomp577b_L
import Definitions.hex_9e.hex_ba.Def_LL_Decomp577b_arcP
import Definitions.hex_3a.hex_bb.Def_LL_Decomp577b_arcQ

namespace LL_Decomp577b

noncomputable section

open Finset Real

noncomputable def majorOne (n₁ n : ℕ) : Set ℝ :=
  {α | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ arcP n ∧
    ∃ a : ℕ, a < q ∧ Nat.Coprime a q ∧
      ∃ z : ℤ, |α - (a : ℝ) / q - z| ≤ 1 / ((q : ℝ) * arcQ n₁ n)}

end

end LL_Decomp577b


