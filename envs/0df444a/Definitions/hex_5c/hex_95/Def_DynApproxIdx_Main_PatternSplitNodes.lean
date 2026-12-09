-- Prove2me | Definitions.hex_5c.hex_95.Def_DynApproxIdx_Main_PatternSplitNodes
-- name    : DynApproxIdx_Main_PatternSplitNodes
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:36:56.916889+00:00
-- url     : https://prove2.me/theorems/5c95ccf9-0b2f-51fc-8b9d-18c899d2d211
-- title:
--   Balanced pattern-level oracle and explicit run-end split candidates
-- statement:
--   The actual intrinsic-level oracle on each half-open interval of a leaf pattern, the ordered last token indices of all maximal symbol runs at a layer, and the set of valid candidate nodes lying in the clipped radius-alpha neighborhoods of these endpoints and the first token.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 7, Lemma 7.14, Computing SplitPts(P), original lines 1478–1497, pp. 36–37. Construction and cardinality of the actual split-point set.

import Definitions.hex_44.hex_ca.Def_DynApproxIdx_Main_FragmentLevel
import Definitions.hex_c2.hex_6a.Def_DynApproxIdx_Main_FragmentHat
import Definitions.hex_db.hex_e1.Def_DynApproxIdx_Main_Oracle

namespace DynApproxIdx.Main

def layerSlice (s : List ParseSymbol) (l r : ℕ) := (s.drop l).take (r-l)

def patternLevelOracle (p : List ℕ) (ps : List FragmentPass) (l r : ℕ) :=
  fragmentLevel (layerSlice (p.map ParseSymbol.letter) l r) ps

/-- Indices of the last tokens of the maximal runs, in increasing order. -/
def layerRunEnds : List ParseSymbol → List ℕ
  | [] => []
  | x::xs =>
    let next := (layerRunEnds xs).map (1+·)
    if xs.head?=some x then next else 0::next

/-- At the selected layer, include every valid token within alpha of the first
token or of a run end. These are the split candidates of Section 7. -/
def patternSplitNodes (s : List ParseSymbol) (alpha : ℕ) : Finset ℕ :=
  (insert 0 (layerRunEnds s).toFinset).biUnion (fun e =>
      (Finset.Icc (e-alpha) (e+alpha)).filter (· < s.length))

end DynApproxIdx.Main


