-- Prove2me | Definitions.hex_57.hex_35.Def_DynApproxIdx_Main_NestingSubstitutionRectangles
-- name    : DynApproxIdx_Main_NestingSubstitutionRectangles
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:28:55.754311+00:00
-- url     : https://prove2.me/theorems/57359567-ed5a-534b-9e54-6cfd3bc38c40
-- title:
--   Static point sets and rectangle queries for a Hamming budget split
-- statement:
--   The concrete rectangle queries on the prepared coordinate planes report precisely the live identifiers whose two dictionary words have sufficiently long prefixes of summed Hamming distance at most k. Deleting the stored physical point indices of one identifier is valid and removes exactly that ID. A uniquely assigned identifier generates at most k+1 incidences over all budget splits.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1, proof of Corollary 6.10, substitution-only nesting queries.

import Definitions.hex_78.hex_1f.Def_DynApproxIdx_Main_NestingEditRectangles
import Definitions.hex_4a.hex_60.Def_DynApproxIdx_Main_SubstitutionCoordinates
namespace DynApproxIdx.Main.NestingSubstitutions
open ErrataDivergence IndexedErrata TerminalPairs NestingEdits SubstitutionCoordinates
def planeH (ids : List ℕ) (left right : ℕ → Word) (m k i : ℕ) :=
  points ids (coordsH i m (dictionary ids left)) (coordsH (k-i) m (dictionary ids right))

def queryH (ids : List ℕ) (live : Set ℕ) (left right : ℕ → Word)
    (m k : ℕ) (p q : Word) : Set ℕ :=
  {id | ∃ i≤k, id∈answers (planeH ids left right m k i) live
    (windowsH i m (dictionary ids left) p) (windowsH (k-i) m (dictionary ids right) q)}
end DynApproxIdx.Main.NestingSubstitutions


