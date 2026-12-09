-- Prove2me | Definitions.hex_c2.hex_6a.Def_DynApproxIdx_Main_FragmentHat
-- name    : DynApproxIdx_Main_FragmentHat
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:24:41.311915+00:00
-- url     : https://prove2.me/theorems/c26ace71-0dda-5f32-8765-c336f7ed88f6
-- title:
--   Original-letter ownership and the actual hat of a fragment in a parse layer
-- statement:
--   The token index owning an original letter offset in a parse layer, and the finite set of such indices touched by all letters of a fragment. Each offset is measured in the spelling of the parse tokens.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 5, Corollary 5.4, original lines 824–830, p. 20. A position-based hat at a layer strictly above the intrinsic cover.

import Definitions.hex_35.hex_93.Def_DynApproxIdx_Main_FragmentCover

namespace DynApproxIdx.Main

/-- Index of the parse-layer token covering an original letter offset. Empty
spellings are skipped. A valid in-text offset meets exactly one token. -/
def fragmentOwner : List ParseSymbol → ℕ → ℕ
  | [],_ => 0
  | x::xs,p => if p < x.spell.length then 0 else 1 + fragmentOwner xs (p-x.spell.length)

/-- Actual layer tokens meeting a half-open fragment, with duplicates removed.
The caller supplies the original letter offset and fragment length. -/
def fragmentHat (s : List ParseSymbol) (offset n : ℕ) : Finset ℕ :=
  (Finset.range n).image (fun t => fragmentOwner s (offset+t))

end DynApproxIdx.Main


