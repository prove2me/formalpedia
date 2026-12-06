-- Prove2me | Definitions.hex_a2.hex_f6.Def_SscBlocks
-- name    : SscBlocks
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:18.786631+00:00
-- url     : https://prove2.me/theorems/a2f674cc-21e5-5f05-a840-46751fd2dcbc
-- title:
--   Block choices in the sparse set cover reduction
-- statement:
--   A block contains selected incidences between a group of input sets and a group of universe elements. The predicates check incidence validity, unique coverage in columns and the distinct sets used in each row.

import Definitions.hex_9e.hex_cb.Def_SscFamilies

namespace Ssc

abbrev Blocks (n m z : ℕ) := Fin z → Fin z → Finset (Fin m × Fin n)

/-- This row constraint counts the distinct sets touched in all columns of one row. -/
def usedRow {n m z : ℕ} (B : Blocks n m z) (p : Fin z) : Finset (Fin m) :=
  (Finset.univ.biUnion (B p)).image Prod.fst

/-- Every candidate block edge has the required endpoints and really is an incidence. -/
def admissible {n m z : ℕ} (sets : Fin m → Finset (Fin n))
    (row : Fin m → Fin z) (col : Fin n → Fin z) (B : Blocks n m z) : Prop :=
  ∀ p q i u, (i,u) ∈ B p q → row i = p ∧ col u = q ∧ u ∈ sets i

/-- Each element must use exactly one edge in its column. -/
def coveredColumns {n m z : ℕ} (col : Fin n → Fin z) (B : Blocks n m z) : Prop :=
  ∀ u, ∃! i, ∃ p, (i,u) ∈ B p (col u)

end Ssc


