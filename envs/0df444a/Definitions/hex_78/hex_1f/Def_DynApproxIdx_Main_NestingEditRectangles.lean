-- Prove2me | Definitions.hex_78.hex_1f.Def_DynApproxIdx_Main_NestingEditRectangles
-- name    : DynApproxIdx_Main_NestingEditRectangles
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:19:42.211323+00:00
-- url     : https://prove2.me/theorems/781f50f8-1b05-592e-a5cd-d9878b1ed646
-- title:
--   Query-independent rectangle point sets for all edit-budget splits
-- statement:
--   Given distinct dictionary identifiers carrying a pair of words, prepare the point sets for all edit-budget splits independently of the query. The resulting rectangle queries project precisely the live identifiers for which two prefixes have summed edit distance within budget. The complete sequence deleting the physical copies of one identifier is valid and removes exactly that identifier's copies. Across all split planes each identifier contributes at most (k+1)3^k rectangle incidences.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1, proof of Corollary 6.10 (edit-distance nesting; the left handle is supplied in reverse orientation).

import Definitions.hex_52.hex_93.Def_DynApproxIdx_Main_IndexedErrataCoordinates
namespace DynApproxIdx.Main.NestingEdits
open ErrataDivergence ErrataBuckets IndexedErrata TerminalPairs
def dictionary (ids : List ℕ) (key : ℕ → Word) : List Entry := ids.map fun id => (id,key id)

/-- One deletion-only point set for each possible split of the edit budget. -/
def plane (ids : List ℕ) (left right : ℕ → Word) (m k i : ℕ) :=
  points ids (coords i m (dictionary ids left)) (coords (k-i) m (dictionary ids right))

def query (ids : List ℕ) (live : Set ℕ) (left right : ℕ → Word)
    (m k : ℕ) (p q : Word) : Set ℕ :=
  {id | ∃ i≤k, id∈answers (plane ids left right m k i) live
    (windows i m (dictionary ids left) p) (windows (k-i) m (dictionary ids right) q)}
end DynApproxIdx.Main.NestingEdits


