-- Prove2me | Definitions.hex_4e.hex_3b.Def_DynApproxIdx_Main_DominatingHat
-- name    : DynApproxIdx_Main_DominatingHat
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:56:22.088843+00:00
-- url     : https://prove2.me/theorems/4e3b61ba-80b2-5f6d-ba83-a95fac3520cb
-- title:
--   Actual layer owners of dominating pieces across aligned fragments
-- statement:
--   The token indices dominated by same-level canonical pieces of one interval and the union of those indices over an ordered collection of intervals, computed from the actual original letter positions in the larger text.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 7, Claim 7.16, original lines 1530–1543, pp. 37–38. Explicit positional sets of dominating owners in both hats of an optimal alignment.

import Definitions.hex_ba.hex_7c.Def_DynApproxIdx_Main_CommonParseSplit

namespace DynApproxIdx.Main

/-- Layer indices contributed by pieces born exactly at the chosen level. The
offset is advanced by the spelling of every piece, irrespective of its level. -/
def pieceDominants (w : List ParseSymbol) (j off : ℕ) : List FragmentPiece → Finset ℕ
  | [] => ∅
  | p::ps =>
    (if p.level=j then fragmentHat w off (fragmentSpelling p.tokens).length else ∅) ∪
      pieceDominants w j (off+(fragmentSpelling p.tokens).length) ps

def blockDominants (P : List ℕ) (ops : List FragmentPass) (w : List ParseSymbol)
    (j off : ℕ) (J : ℕ × ℕ) : Finset ℕ :=
  pieceDominants w j (off+J.1) (fragmentCover 0 (layerSlice (P.map ParseSymbol.letter) J.1 J.2) ops)

def alignedDominants (P : List ℕ) (ops : List FragmentPass) (w : List ParseSymbol)
    (j off : ℕ) (I : List (ℕ × ℕ)) : Finset ℕ :=
  I.toFinset.biUnion (blockDominants P ops w j off)

end DynApproxIdx.Main


