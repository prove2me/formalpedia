-- Prove2me | Definitions.hex_2c.hex_f9.Def_DynApproxIdx_Main_MedianReference
-- name    : DynApproxIdx_Main_MedianReference
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:19:40.135868+00:00
-- url     : https://prove2.me/theorems/2cf9e6f6-8f75-514d-93c0-54d617df1556
-- title:
--   Median-word reference for lexicographically sorted dictionary handles
-- statement:
--   The median rank selects an existing word in every nonempty sorted catalog. At the first position where an unexhausted query differs from this reference, the maximal terminal interval sharing the query prefix lies entirely on one side of the median and contains at most half the catalog, including when there are duplicates.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, reference-path choice for static errata constructions with LCP access.

import Definitions.hex_7c.hex_aa.Def_DynApproxIdx_Main_MajorityReference
import Definitions.hex_7e.hex_6f.Def_DynApproxIdx_Main_TerminalPrefixSearch
namespace DynApproxIdx.Main.MedianReference
open ErrataDivergence MajorityReference
/-- The selected word is an existing opaque dictionary handle whenever the input is nonempty. -/
def pivot (keys : List Word) := keys[keys.length/2]?.getD []
def offPrefix (keys : List Word) (p : Word) := p.take (lcp (pivot keys) p+1)
end DynApproxIdx.Main.MedianReference


