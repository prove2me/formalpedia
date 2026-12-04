-- Prove2me | Definitions.hex_d9.hex_68.Def_DynStrings_Supplement_NeededPairs
-- name    : DynStrings_Supplement_NeededPairs
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T20:31:01.542121+00:00
-- url     : https://prove2.me/theorems/d9689adb-87e8-5040-a78c-f2872d9d2d02
-- title:
--   Order entries needed by a collection
-- statement:
--   The set $R(W)$ consists of pairs $(A,k)$ where $k≥2$ is even, $A$ is active in round $k$, and $A$ occurs in the level-$(k-1)$ word of some member of $W$ whose level word has at least two symbols.
-- source:
--   Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space, Section 7.3, p. 35. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf#page=35

import Definitions.hex_1b.hex_4c.Def_DynStrings_Parse

namespace DynStrings.Supplement

open DynStrings

/-- The order entries needed by a collection, denoted `R(W)` in Section 7.3.
A pair consists of a symbol and the even block round in which it is used. -/
def neededPairs {α : Type} [DecidableEq α]
    (lt : ℕ → StrSym α → StrSym α → Prop) (W : Multiset (List α)) :
    Set (StrSym α × ℕ) :=
  {p | Even p.2 ∧ 2 ≤ p.2 ∧ Active p.2 p.1 ∧
    ∃ X ∈ W, (level lt X (p.2 - 1)).length ≠ 1 ∧ p.1 ∈ level lt X (p.2 - 1)}

end DynStrings.Supplement


