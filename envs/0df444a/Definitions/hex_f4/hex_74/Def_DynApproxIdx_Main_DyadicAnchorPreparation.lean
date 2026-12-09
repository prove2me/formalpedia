-- Prove2me | Definitions.hex_f4.hex_74.Def_DynApproxIdx_Main_DyadicAnchorPreparation
-- name    : DynApproxIdx_Main_DyadicAnchorPreparation
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:46:39.631282+00:00
-- url     : https://prove2.me/theorems/f4740064-7a6d-556a-9b08-307c57a91ce0
-- title:
--   Bounded live sources for dyadic anchor dictionary preparation
-- statement:
--   At the completion of a dyadic birth interval, select the exact containing pieces from the delayed live cover and repack their stable word references.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_52.hex_fe.Def_DynApproxIdx_Main_FrozenAnchorCompaction
import Definitions.hex_06.hex_52.Def_DynApproxIdx_Main_DelayedDyadicCover

namespace DynApproxIdx.Main.DyadicAnchorPreparation
open FrozenAnchorBlocks FrozenAnchorCompaction

/-- The active dyadic blocks are followed by at most two most-recent births. -/
inductive Piece where
  | completed (level number : ℕ)
  | individual (birth : ℕ)
  deriving DecidableEq

def start : Piece→ℕ
  | .completed h j=>j*2^h
  | .individual i=>i

def size : Piece→ℕ
  | .completed h _=>2^h
  | .individual _=>1

def births (p : Piece) := List.range' (start p) (size p)

def cover (n : ℕ) := (DelayedDyadic.blocks n).map (fun b=>Piece.completed b.1 b.2)++
  (DelayedDyadic.recent n).map Piece.individual

/-- At the end of one birth interval, every active source is either wholly
inside it or wholly before it. Select the participating sources by one test. -/
def window (h j : ℕ) :=
  (cover ((j+1)*2^h)).filter (fun p=>decide (j*2^h≤ start p))

def build (source : Piece→Block) (h j : ℕ) := repack ((window h j).map source)

end DynApproxIdx.Main.DyadicAnchorPreparation


