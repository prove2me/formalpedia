-- Prove2me | Definitions.hex_15.hex_c6.Def_DynApproxIdx_Main_FrozenAnchorDirectory
-- name    : DynApproxIdx_Main_FrozenAnchorDirectory
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:34:21.091571+00:00
-- url     : https://prove2.me/theorems/15c644a7-6019-56df-b9d8-db64fb121da1
-- title:
--   Deletion directory for frozen anchor identifiers
-- statement:
--   Locate the first live dictionary identifier at a given raw position in a balanced gap tree, even when many inactive positions coincide, and deactivate that exact immutable identifier.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_ff.hex_5f.Def_DynApproxIdx_Main_FrozenAnchorCoordinates
import Definitions.hex_7e.hex_6f.Def_DynApproxIdx_Main_TerminalPrefixSearch

namespace DynApproxIdx.Main.FrozenAnchorDirectory
open MeasuredSequence FrozenAnchorCoordinates TerminalPrefixSearch

def count (s : Store) := (s.map MeasuredSequence.Tree.count).getD 0

def firstTree : Node → ℕ×ℕ
  | .leaf g _ => (if g.alive then 0 else 1,1)
  | .two _ _ _ a b =>
    let z:=if 0<a.measure.2 then firstTree a else let r:=firstTree b;(a.count+r.1,r.2)
    (z.1,z.2+1)
  | .three _ _ _ a b c =>
    let z:=if 0<a.measure.2 then firstTree a else if 0<b.measure.2 then let r:=firstTree b;(a.count+r.1,r.2)
      else let r:=firstTree c;(a.count+b.count+r.1,r.2)
    (z.1,z.2+1)

def first (s : Store) := (s.map firstTree).getD (0,0)

def lower (s : Store) (center : ℕ) :=
  seek (Nat.clog 2 (count s+1)) 0 (count s) (fun q=>decide (center≤(FrozenAnchorCoordinates.read s q).1.1))

/-- Lower-bound the coordinate and skip all inactive ranks with a measured
split and a single descent. A final ordinal probe identifies an exact match. -/
def locate (s : Store) (center : ℕ) : Option ℕ × ℕ :=
  let lowerRead:=lower s center
  let k:=lowerRead.1
  let right:=(divide operations s k).2
  let alive:=first right
  let id:=k+alive.1
  let splitWork:=(s.map (fun t=>splitCost operations t k)).getD 0
  let work:=lowerRead.2.length*(levels s+1)+splitWork+alive.2
  if id<count s then
    let row:=FrozenAnchorCoordinates.read s id
    (if row.1.1=center then some id else none,work+row.2)
  else (none,work)

/-- A live dictionary ID is marked inactive without disturbing any gap,
so later suffix translations and stable-ID lookups keep their coordinates. -/
def clearTree (rank : ℕ) : Node → Node×ℕ
  | .leaf g _ => (tip operations ⟨g.delta,false⟩,1)
  | .two _ _ _ a b =>
    if rank<a.count then let r:=clearTree rank a;(pair operations r.1 b,r.2+1)
    else let r:=clearTree (rank-a.count) b;(pair operations a r.1,r.2+1)
  | .three _ _ _ a b c =>
    if rank<a.count then let r:=clearTree rank a;(triple operations r.1 b c,r.2+1)
    else if rank<a.count+b.count then let r:=clearTree (rank-a.count) b;(triple operations a r.1 c,r.2+1)
    else let r:=clearTree (rank-(a.count+b.count)) c;(triple operations a b r.1,r.2+1)

def erase (s : Store) (center : ℕ) : Store × Option ℕ × ℕ :=
  let r:=locate s center
  match s,r.1 with
  | some t,some id=>let z:=clearTree id t;(some z.1,some id,r.2+z.2)
  | _,_ =>(s,none,r.2)

end DynApproxIdx.Main.FrozenAnchorDirectory


