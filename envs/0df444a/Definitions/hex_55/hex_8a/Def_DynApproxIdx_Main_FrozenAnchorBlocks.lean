-- Prove2me | Definitions.hex_55.hex_8a.Def_DynApproxIdx_Main_FrozenAnchorBlocks
-- name    : DynApproxIdx_Main_FrozenAnchorBlocks
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:41:24.533251+00:00
-- url     : https://prove2.me/theorems/558ad9a8-94a9-52d2-9954-58d86c8fde11
-- title:
--   Frozen dictionary blocks for concrete dynamic anchor edits
-- statement:
--   Store immutable raw-version references in each static two-sided dictionary and retain its stable coordinate directory across edits.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_03.hex_93.Def_DynApproxIdx_Main_LocatedAnchorCatalog
import Definitions.hex_15.hex_c6.Def_DynApproxIdx_Main_FrozenAnchorDirectory

namespace DynApproxIdx.Main.FrozenAnchorBlocks
open FrozenAnchorCoordinates MeasuredSequence AnchorCatalog AnchorPatchCoordinates LocatedAnchorCatalog

/-- The pattern-search key is a pair of word slices of the immutable text
version at insertion. Its position in a frozen block is its dictionary ID. -/
structure Ref where
  version : ℕ
  span : Span

def Ref.word (texts : ℕ → List ℕ) (r : Ref) := r.span.entry (texts r.version)

structure Block where
  table : Array Ref
  positions : Store

def Ready (b : Block) := Sound FrozenAnchorCoordinates.operations b.positions ∧
  (flatten b.positions).length=b.table.size

def active {α : Type} : List (ℕ×Bool) → List α → List (ℕ×α)
  | (x,true)::xs,a::as => (x,a)::active xs as
  | (_,false)::xs,_::as => active xs as
  | _,_ => []

def view (texts : ℕ → List ℕ) (b : Block) : List Located :=
  active (observed 0 (flatten b.positions)) (b.table.toList.map (Ref.word texts))

def pool (texts : ℕ → List ℕ) (blocks : List Block) := blocks.flatMap (view texts)

def grow : List Gap → Store×ℕ
  | [] => (none,0)
  | g::gs => let z:=grow gs;let tip:=some (tip FrozenAnchorCoordinates.operations g)
             (cat FrozenAnchorCoordinates.operations tip z.1,z.2+joinCost tip z.1)

/-- The constructor takes already position-ordered references. Building a new
batch never reads the distant unchanged dictionary words. -/
def pack (entries : List (ℕ×Ref)) : Block×ℕ :=
  let positions:=entries.map (fun x=>(x.1,true))
  let z:=grow (distances 0 positions)
  (⟨(entries.map Prod.snd).toArray,z.1⟩,z.2+2*entries.length)

def fresh (version : ℕ) (spans : List Span) := pack (spans.map (fun s=>(s.center,⟨version,s⟩)))

/-- Remove each changed raw center from one block. The returned list is
exactly the stream of immutable IDs to delete in that block's range index. -/
def retire : Store → List ℕ → Store×List ℕ×ℕ
  | s,[] => (s,[],0)
  | s,p::ps => let t:=FrozenAnchorDirectory.erase s p;let z:=retire t.1 ps
               (z.1,t.2.1.toList++z.2.1,t.2.2+z.2.2)

structure Change where
  block : Block
  retired : List ℕ
  work : ℕ

def advance (b : Block) (lost : List ℕ) (edits : List (Bool×ℕ)) : Change :=
  let killed:=retire b.positions lost
  let shifted:=shifts killed.1 edits
  ⟨⟨b.table,shifted.1⟩,killed.2.1,killed.2.2+shifted.2⟩

/-- Edit every current frozen block, then append one new block consisting
of the new local anchors. The untouched dictionary tables stay immutable. -/
def revise (blocks : List Block) (result : MeasuredAnchorCatalogEdit.Result) (edits : List (Bool×ℕ)) (version : ℕ) :=
  let updates:=blocks.map (fun b=>advance b (result.removed.map Span.center) edits)
  let newest:=fresh version result.inserted
  (updates.map Change.block++[newest.1],updates.map Change.retired,(updates.map Change.work).sum+newest.2)

def flags (s : Store) := (observed 0 (flatten s)).map Prod.snd

def disable (before : List Bool) (ids : List ℕ) := ids.foldl (fun bits id=>bits.set id false) before

end DynApproxIdx.Main.FrozenAnchorBlocks


