-- Prove2me | Definitions.hex_02.hex_07.Def_DynApproxIdx_Main_WeightedPayloadTrace
-- name    : DynApproxIdx_Main_WeightedPayloadTrace
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:35:49.789803+00:00
-- url     : https://prove2.me/theorems/0207ca0a-3f4a-56b9-84dc-acaea8dd4e64
-- title:
--   Dictionary payloads grouped by their weighted-search comparison
-- statement:
--   The actual lower and upper dictionary payloads of a weighted search are a permutation of the concatenation of the comparison packets. Packet i contains at most two dictionaries, each of population at most the initial population divided by 2^i. The equal bucket has population at most the same bound at the last comparison.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, weighted errata search.

import Definitions.hex_c8.hex_d7.Def_DynApproxIdx_Main_ErrataRankTrace
import Definitions.hex_55.hex_8c.Def_DynApproxIdx_Main_StaticTerminalCatalogs

namespace DynApproxIdx.Main.WeightedPayloadTrace
open ErrataBuckets ErrataRankTrace BatchedErrata StaticCatalogs

/-- Dictionary payload handles in comparison order, retaining the group emitted at
each weighted routing step. Only the handles need be read during a query. -/
def packets (bs : List Bucket) (q : ℕ) :=
  (emitted q (hierarchy bs)).map (payloads bs)

end DynApproxIdx.Main.WeightedPayloadTrace


