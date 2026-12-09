-- Prove2me | Definitions.hex_74.hex_01.Def_DynApproxIdx_Main_ErrataLightCalls
-- name    : DynApproxIdx_Main_ErrataLightCalls
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:32:08.193914+00:00
-- url     : https://prove2.me/theorems/740161a8-40bd-5029-b34e-8ecf7019566c
-- title:
--   Population of the matched light trie child
-- statement:
--   Every unchanged-budget call in the actual batched edit search has at most half the original number of dictionary entries and a strictly shorter query. Its population is bounded by the exact trie child for the first off-reference query letter. Entries with repeated identifiers or strings are counted with full multiplicity.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, weighted errata search.

import Definitions.hex_e3.hex_ff.Def_DynApproxIdx_Main_BatchedErrataSearch

namespace DynApproxIdx.Main.ErrataLightCalls
open ErrataDivergence BatchedErrata ErrataBuckets MajorityReference

/-- Population of the trie child followed by the unique continuation at unchanged budget. -/
def population (r p : Word) (db : List Entry) :=
  (follow (db.map Prod.snd) (p.take (lcp r p+1))).length
end DynApproxIdx.Main.ErrataLightCalls


