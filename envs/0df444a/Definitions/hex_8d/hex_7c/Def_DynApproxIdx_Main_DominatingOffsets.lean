-- Prove2me | Definitions.hex_8d.hex_7c.Def_DynApproxIdx_Main_DominatingOffsets
-- name    : DynApproxIdx_Main_DominatingOffsets
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:21:58.698578+00:00
-- url     : https://prove2.me/theorems/8d7c260b-dcb3-58ea-86c8-b7612c5de284
-- title:
--   Shared original offsets of dominating parse pieces
-- statement:
--   Relative original-letter offsets covered by the dominating pieces of an exact block. These offsets are shared across arbitrary pattern and text exteriors and identify the same top-level canonical symbols on both sides.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 7, Lemma 7.14 and Claim 7.16, lines 1501–1516 and 1530–1555. The synchronized nodes contributed by an exact aligned block, including every token represented by a repeated-symbol piece.

import Definitions.hex_4e.hex_3b.Def_DynApproxIdx_Main_DominatingHat

namespace DynApproxIdx.Main

/-- Raw offsets belonging to a canonical piece born at level `j`, computed
solely from the common exact block. This set is independent of either parse
exterior, even though its two images have different absolute token indices. -/
def dominatingOffsets (j : ℕ) : List FragmentPiece → Finset ℕ
  | [] => ∅
  | p::ps => (if p.level=j then Finset.range (fragmentSpelling p.tokens).length else ∅) ∪
      (dominatingOffsets j ps).image ((fragmentSpelling p.tokens).length+·)

/-- Offsets to tag in an exact block of the pattern. -/
def blockDominatingOffsets (P : List ℕ) (ops : List FragmentPass) (j : ℕ) (J : ℕ × ℕ) :=
  dominatingOffsets j (fragmentCover 0 (layerSlice (P.map ParseSymbol.letter) J.1 J.2) ops)

end DynApproxIdx.Main


