-- Prove2me | Definitions.hex_ae.hex_be.Def_PricingWithTips3DM_f0a77a180f083da2f1ffea97
-- name    : PricingWithTips3DM_f0a77a180f083da2f1ffea97
-- status  : Definition
-- author  : @qmaai2907271020
-- created : 2026-10-22T21:07:04.121772+00:00
-- url     : https://prove2.me/theorems/aebebe9f-798c-4505-a8ce-4e957375d95f
-- title:
--   PricingWithTips 3DM dependency: CLRSLean.Chapter_34.Section_34_4_NP_Completeness_Proofs.GeneralClique.OccurrenceReduction.Machine.OccurrenceRowsSemantics
-- statement:
--   A private, kernel-checked dependency module used by the formal NP-hardness proof for three-dimensional matching and Theorems 4.1 and 4.2 of arXiv:2507.10872.
-- source:
--   https://github.com/tanktechnology/CLRS-Lean

import Definitions.hex_15.hex_b3.Def_PricingWithTips3DM_07ce207c6c7e1adb615d8bc6
import Mathlib.Tactic
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false

/-!
# Indexed occurrence rows: agreement with semantic enumeration

The machine-facing recursive row stream is identified with the public
row-major `indexedOccurrences` list paired with its zero-based vertex indices.
-/

noncomputable section

namespace CLRS
namespace Chapter34
namespace Turing
namespace TMClique

open PolyBuilder

/-- Encode a semantic occurrence list using consecutive vertex indices. -/
def encodeIndexedOccurrenceListRowsFrom (vertex : Nat)
    (occurrences : List IndexedOccurrence) : List UnaryFrameSym :=
  (occurrences.zipIdx vertex).flatMap fun entry =>
    encodeUnaryFrame (indexedOccurrenceRowValues entry.2 entry.1) ++
      [UnaryFrameSym.frameEnd]

private theorem encodeIndexedOccurrenceListRowsFrom_append
    (vertex : Nat) (left right : List IndexedOccurrence) :
    encodeIndexedOccurrenceListRowsFrom vertex (left ++ right) =
      encodeIndexedOccurrenceListRowsFrom vertex left ++
        encodeIndexedOccurrenceListRowsFrom (vertex + left.length) right := by
  simp [encodeIndexedOccurrenceListRowsFrom, List.zipIdx_append,
    List.flatMap_append]

private theorem encodeIndexedClauseRowsFrom_eq_listFrom
    (vertex clauseIndex positionIndex : Nat) (clause : Clause) :
    encodeIndexedClauseRowsFrom vertex clauseIndex clause =
      encodeIndexedOccurrenceListRowsFrom vertex
        (indexedClauseOccurrencesFrom clauseIndex positionIndex clause) := by
  induction clause generalizing vertex positionIndex with
  | nil =>
      rfl
  | cons literal clause ih =>
      rw [encodeIndexedClauseRowsFrom, indexedClauseOccurrencesFrom]
      rw [ih (vertex + 1) (positionIndex + 1)]
      simp [encodeIndexedOccurrenceListRowsFrom,
        indexedOccurrenceRowValues, List.append_assoc]

private theorem encodeIndexedOccurrenceRowsFrom_eq_listFrom
    (vertex clauseIndex : Nat) (formula : CNF) :
    encodeIndexedOccurrenceRowsFrom vertex clauseIndex formula =
      encodeIndexedOccurrenceListRowsFrom vertex
        (indexedOccurrencesFrom clauseIndex formula) := by
  induction formula generalizing vertex clauseIndex with
  | nil => rfl
  | cons clause formula ih =>
      rw [encodeIndexedOccurrenceRowsFrom, indexedOccurrencesFrom,
        encodeIndexedOccurrenceListRowsFrom_append]
      unfold indexedClauseOccurrences
      rw [← encodeIndexedClauseRowsFrom_eq_listFrom vertex clauseIndex 0 clause]
      have hlength :
          (indexedClauseOccurrencesFrom clauseIndex 0 clause).length =
            clause.length := by
        simpa [indexedClauseOccurrences] using
          indexedClauseOccurrences_length clauseIndex clause
      rw [hlength]
      rw [ih]

/-- Public machine rows are exactly the rows of the semantic indexed
occurrence enumeration paired with vertices `0, ..., n-1`. -/
theorem encodeIndexedOccurrenceRows_eq_indexedOccurrences (formula : CNF) :
    encodeIndexedOccurrenceRows formula =
      (indexedOccurrences formula).zipIdx.flatMap fun entry =>
        encodeUnaryFrame (indexedOccurrenceRowValues entry.2 entry.1) ++
          [UnaryFrameSym.frameEnd] := by
  exact encodeIndexedOccurrenceRowsFrom_eq_listFrom 0 0 formula

end TMClique
end Turing
end Chapter34
end CLRS


