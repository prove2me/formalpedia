-- Prove2me | Definitions.hex_52.hex_fe.Def_DynApproxIdx_Main_FrozenAnchorCompaction
-- name    : DynApproxIdx_Main_FrozenAnchorCompaction
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:44:21.273333+00:00
-- url     : https://prove2.me/theorems/52fedcbb-e169-5ae4-b1ff-902738b959ad
-- title:
--   Rebuild immutable anchor dictionaries from their actual active slice references
-- statement:
--   Probe each immutable table ordinal in the current gap directory, merge its live versioned references in position order, and pack the next immutable table and balanced gap directory.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_55.hex_8a.Def_DynApproxIdx_Main_FrozenAnchorBlocks

namespace DynApproxIdx.Main.FrozenAnchorCompaction
open FrozenAnchorCoordinates FrozenAnchorBlocks

abbrev Tagged := ℕ×Ref

def ordered (a b : Tagged) := decide (a.1≤b.1)

/-- Read actual table ordinals rather than uncompressed dictionary words. An
inactive ID never enters the new immutable-position ordering. -/
def scan (b : Block) : List Tagged × ℕ :=
  let probes:=List.ofFn fun i : Fin b.table.size =>
    let r:=FrozenAnchorCoordinates.read b.positions i.val
    (r.1,b.table[i],r.2+1)
  (probes.filterMap (fun x=>if x.1.2 then some (x.1.1,x.2.1) else none),
    (probes.map (fun x=>x.2.2)).sum)

/-- Merge the sorted active references of each frozen source. At a dyadic
checkpoint only the logarithmic number of blocks in the birth interval enter. -/
def gather : List Block → List Tagged×ℕ
  | [] => ([],0)
  | b::bs => let xs:=scan b;let ys:=gather bs
             (List.merge xs.1 ys.1 ordered,xs.2+ys.2+xs.1.length+ys.1.length)

def mass (bs : List Block) := (bs.map (fun b=>b.table.size)).sum

def repack (bs : List Block) : Block×ℕ :=
  let records:=gather bs
  let built:=pack records.1
  (built.1,records.2+built.2)

end DynApproxIdx.Main.FrozenAnchorCompaction


