-- Prove2me | Definitions.hex_3a.hex_7e.Def_MAH_Ruler
-- name    : MAH_Ruler
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T16:27:14.975486+00:00
-- url     : https://prove2.me/theorems/3a7e34d3-9374-5c89-9210-d33c789b7227
-- title:
--   The $(d,b)$-ruler
-- statement:
--   The $(d,b)$-ruler of Definition 3.1. For $d\ge0$ and $b\ge1$, the $(0,b)$-ruler is the empty sequence, and the $(d,b)$-ruler for $d\ge1$ is
--
--   $$
--   \vec h=(\vec h^{(1)},\,d,\,\vec h^{(2)},\,d,\,\dots,\,d,\,\vec h^{(b)}),
--   $$
--
--   where each $\vec h^{(i)}$ is a copy of the $(d-1,b)$-ruler. For example, the $(2,2)$-ruler is $(1,2,1)$, and the $(3,2)$-ruler is $(1,2,1,3,1,2,1)$, the familiar ruler sequence.
--
--   The random sequences $H_1,H_2,\dots$ in the paper's algorithms are meant to approximate this sequence; hyporulers and hyperrulers are the two relaxations used in the analysis.
--
--   **Formalization Note** The sequence is a `List ℕ`, built with `List.intercalate` from `b` copies of the previous level.
-- source:
--   Hoza, Multi-Access Randomness Saves Space, Even for Halting Algorithms (STOC 2027 submission #92), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/92.pdf, Section 3, Definition 3.1 (PDF p. 5)

import Mathlib

/-!
Hoza, STOC 2027 submission #92, Definition 3.1 (PDF p. 5): the `(d, b)`-ruler.
-/

namespace MultiAccessLogspace.Halting

/-- The `(d, b)`-ruler (Definition 3.1): the `(0, b)`-ruler is empty, and the `(d + 1, b)`-ruler is
`(r, d + 1, r, d + 1, …, d + 1, r)` with `b` copies of the `(d, b)`-ruler `r`. -/
def ruler (b : ℕ) : ℕ → List ℕ
  | 0 => []
  | d + 1 => List.intercalate [d + 1] (List.replicate b (ruler b d))

end MultiAccessLogspace.Halting


