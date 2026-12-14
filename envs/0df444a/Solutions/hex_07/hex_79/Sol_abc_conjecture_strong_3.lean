-- Prove2me | solution 3 for abc_conjecture_strong
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-14T16:49:19.199058+00:00
-- url     : https://prove2.me/submissions/31dcaeaa-ff59-4bc0-93ff-7f934764b91f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_2b.hex_1f.Def_NConjecture_Defs
import Theorems.hex_d2.hex_d1.Thm_NConjecture_n_conjecture_four
import Theorems.hex_0c.hex_be.Thm_NConjecture_n_conjecture_four_implies_abc

open scoped BigOperators

/-!
`abc_conjecture_strong`, reduced to the `n = 4` case of the Browkin–Brzeziński
`n`-conjecture.

The reduction is the `4`-tuple `(a³, b³, 3abc, −c³)` attached to an abc triple: it is
admissible (sum `a³ + b³ + 3abc − c³ = 0`, gcd `1`, no vanishing subsum), its maximal entry is
`c³` and its radical is that of `3abc`.  The `n = 4` exponent is `2·4 − 5 = 3`, so the
`n`-conjecture bounds `c³` by `rad(abc)^{3+ε}`, which is abc with exponent `1 + ε/3`.

Only `NConjecture.n_conjecture_four` is used as an input; the conditional step is the proved
platform theorem `NConjecture.n_conjecture_four_implies_abc`.
-/

theorem solution (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ,
        0 < a → 0 < b → 0 < c →
        Nat.Coprime a b → Nat.Coprime b c → Nat.Coprime a c →
        a + b = c →
        (c : ℝ) < K * (∏ p ∈ (a * b * c).primeFactors, (p : ℝ)) ^ (1 + ε) :=
  NConjecture.n_conjecture_four_implies_abc NConjecture.n_conjecture_four ε hε
