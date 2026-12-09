-- Prove2me | Definitions.hex_05.hex_fd.Def_DynApproxIdx_Main_FrozenAnchorRectangleQuery
-- name    : DynApproxIdx_Main_FrozenAnchorRectangleQuery
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:42:23.703769+00:00
-- url     : https://prove2.me/theorems/05fd2ea5-9d09-5285-99b7-64c01b5448ff
-- title:
--   Two-sided pattern queries of live frozen anchor blocks
-- statement:
--   Use the fixed two-sided dictionaries of immutable text slices. The deletion and positional directories translate every reported immutable identifier into its current raw anchor position.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_55.hex_8a.Def_DynApproxIdx_Main_FrozenAnchorBlocks
import Definitions.hex_bc.hex_80.Def_DynApproxIdx_Main_RectangleAnchorTrace

namespace DynApproxIdx.Main.FrozenAnchorRectangleQuery
open FrozenAnchorBlocks AnchorCatalog FrozenAnchorCoordinates AnchorRect

/-- The order and both dictionary keys belong to the immutable table.
Coordinates and deletion bits are read from the separate current directory. -/
def key (texts : ℕ→List ℕ) (b : Block) (i : ℕ) : Entry :=
  ((b.table[i]?).map (Ref.word texts)).getD (0,[],[])

def live (b : Block) : Set ℕ := {i | (FrozenAnchorCoordinates.read b.positions i).1.2=true}

/-- One prepared two-sided dictionary search returns stable IDs. Only returned
IDs need an ordinal lookup to translate their coordinates to the current text. -/
def search (κ : QKind) (k : ℕ) (P : List ℕ) (cut : ℕ) (texts : ℕ→List ℕ) (b : Block) : Set ℕ :=
  let ids:=List.range b.table.size
  let left:=fun i=>(key texts b i).2.1.reverse
  let right:=fun i=>(key texts b i).2.2
  match κ with
  | .oneE | .allE=>NestingEdits.query ids (live b) left right P.length k (P.take cut).reverse (P.drop cut)
  | .oneH | .allH=>NestingSubstitutions.queryH ids (live b) left right P.length k (P.take cut).reverse (P.drop cut)

/-- A trace record can be emitted directly from its split-slot, level, and the
coordinate of a stable hit in any current frozen block. -/
noncomputable def results (κ : QKind) (k level : ℕ) (P : List ℕ) (p : List ParseSymbol)
    (alpha : ℕ) (texts : ℕ→List ℕ) (blocks : List Block) : Set SplitRecord :=
  {r | ∃ slot<(slots p alpha).length, ∃ b∈blocks, ∃ id∈ search κ k P (splitAtSlot p alpha slot) texts b,
    r=(slot,level,(FrozenAnchorCoordinates.read b.positions id).1.1)}

end DynApproxIdx.Main.FrozenAnchorRectangleQuery


