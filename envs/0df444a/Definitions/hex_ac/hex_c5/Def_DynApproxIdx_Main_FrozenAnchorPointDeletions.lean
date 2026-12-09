-- Prove2me | Definitions.hex_ac.hex_c5.Def_DynApproxIdx_Main_FrozenAnchorPointDeletions
-- name    : DynApproxIdx_Main_FrozenAnchorPointDeletions
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:43:26.452946+00:00
-- url     : https://prove2.me/theorems/acc5a47c-37a0-532b-b5d4-751efad198b4
-- title:
--   Physical point deletions for a frozen anchor dictionary
-- statement:
--   Translate each genuinely retired stable identifier to its full list of physical point slots in each edit or Hamming error-budget plane.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_05.hex_fd.Def_DynApproxIdx_Main_FrozenAnchorRectangleQuery

namespace DynApproxIdx.Main.FrozenAnchorPointDeletions
open FrozenAnchorBlocks FrozenAnchorRectangleQuery FrozenAnchorCoordinates TerminalPairs

def activeIDs (s : Store) : Set ℕ := {i | (FrozenAnchorBlocks.flags s)[i]?=some true}

/-- Frozen immutable coordinates of a fixed error-budget plane. Points refer
to the block-local ordinal and keep their original spatial positions. -/
def tiles (edit : Bool) (texts : ℕ→List ℕ) (b : Block) (m k plane : ℕ) :=
  let left:=fun i=>(key texts b i).2.1.reverse
  let right:=fun i=>(key texts b i).2.2
  if edit then NestingEdits.plane (List.range b.table.size) left right m k plane
  else NestingSubstitutions.planeH (List.range b.table.size) left right m k plane

/-- Every deletion is a deletion of a concrete physical point slot, as
required by the decremental rectangle data structure's word-RAM input. -/
def mutations (pts : List Point) (retired : List ℕ) : List RROp :=
  retired.flatMap (fun id=>(copyIndices pts id).map RROp.del)

end DynApproxIdx.Main.FrozenAnchorPointDeletions


