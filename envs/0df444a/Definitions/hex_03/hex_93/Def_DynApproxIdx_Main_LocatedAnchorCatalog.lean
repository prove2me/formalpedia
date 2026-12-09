-- Prove2me | Definitions.hex_03.hex_93.Def_DynApproxIdx_Main_LocatedAnchorCatalog
-- name    : DynApproxIdx_Main_LocatedAnchorCatalog
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:39:25.650474+00:00
-- url     : https://prove2.me/theorems/03938913-e89d-595e-b040-91f2c33d80fc
-- title:
--   Located physical anchor catalogue for a dynamic text
-- statement:
--   Record each true physical anchor together with its raw-letter center and its two indexed dictionary words.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_32.hex_9d.Def_DynApproxIdx_Main_MeasuredAnchorPositionTransport

namespace DynApproxIdx.Main.LocatedAnchorCatalog
open AnchorCatalog AnchorPatchCoordinates IndexedAnchorRows FrozenAnchorCoordinates

abbrev Located := ℕ × Entry

def render (text : List ℕ) (s : Span) : Located := (s.center,s.entry text)
def drift (edits : List (Bool×ℕ)) (row : Located) : Located := (moved edits row.1,row.2)

/-- The ordered physical catalogue at this shared layer, including the
current anchor position and both immutable dictionary strings. -/
def snapshot (s : RowSeq) (text : List ℕ) (a reach : ℕ) :=
  (collect s a reach (counted s) 0).1.map (render text)

end DynApproxIdx.Main.LocatedAnchorCatalog


