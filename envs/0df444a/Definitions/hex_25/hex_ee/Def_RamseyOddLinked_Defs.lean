-- Prove2me | Definitions.hex_25.hex_ee.Def_RamseyOddLinked_Defs
-- name    : RamseyOddLinked_Defs
-- status  : Definition
-- author  : @LG
-- created : 2026-12-13T01:20:52.773167+00:00
-- url     : https://prove2.me/theorems/25eefb9b-3c51-55ce-a456-e875cb30bcce
-- title:
--   Odd-linked double star and Ramsey orders (source verbatim)
-- statement:
--   Transplanted verbatim from the source: oddLinkedDoubleStar n m p (the tree on Fin(2p+1) ⊕ (Fin n ⊕ Fin m) with a path on Fin(2p+1), n leaves at endpoint 0 and m leaves at endpoint Fin.last(2p), via SimpleGraph.fromRel), and ramseyOrders T (the set of positive N such that every graph G on Fin N contains T via injective homomorphism in G or its complement).
-- source:
--   https://github.com/lefttosolve2/open-math-agents/blob/main/statements/ramsey-number-odd-linked-double-stars.lean ; https://arxiv.org/html/2611.19632v1#Thmconjecture2

import Mathlib

namespace RamseyOddLinked

open SimpleGraph

/-- The path includes both star centres. The other two summands index their
respective leaves. The relation is symmetrized by `fromRel`. -/
def oddLinkedDoubleStar (n m p : ℕ) :
    SimpleGraph (Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m)) :=
  SimpleGraph.fromRel fun u v =>
    match u, v with
    | .inl i, .inl j => (pathGraph (2 * p + 1)).Adj i j
    | .inl i, .inr (.inl _) => i = 0
    | .inl i, .inr (.inr _) => i = Fin.last (2 * p)
    | _, _ => False

/-- The red edges form G and the blue edges form its complement.
Containment via an injective homomorphism allows extra edges in either colour. -/
def ramseyOrders {V : Type} (T : SimpleGraph V) : Set ℕ :=
  {N | 0 < N ∧ ∀ G : SimpleGraph (Fin N), T ⊑ G ∨ T ⊑ Gᶜ}

end RamseyOddLinked


