-- Prove2me | Definitions.hex_72.hex_55.Def_SscChildShape
-- name    : SscChildShape
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:19:08.563809+00:00
-- url     : https://prove2.me/theorems/7255cd6c-713e-5910-9c5b-4f02f61a7461
-- title:
--   Full child directory and vertex-order correctness
-- statement:
--   Proves the serialized child directory has the specified edge count, retained-vertex order, packet-key order and vertex port lists.

import Definitions.hex_12.hex_d2.Def_SscChildRows
import Definitions.hex_9a.hex_de.Def_SscDirectoryOrder

namespace Ssc.D1.ChildShape

open WordCode WordFunction WordRecords ChildGeometry PortDirectory EndpointMachine ChildFrame ChildRows NetworkOrder DirectoryOrder

variable {l r e a : ℕ} (B : Group l r e a) (lp : Fin l→List (Fin e)) (rp : Fin r→List (Fin e))
variable (ld : Fin l→List Bool) (rd : Fin r→List Bool)
variable (lr : ∀v,∀j∈lp v,B.layout.rowSide j=B.leftColors v) (rr : ∀v,∀j∈rp v,B.layout.colSide j=B.rightColors v)

def leftOrder := (fin l).whereTrue (fun v=>B.leftColors v=B.target)
def rightOrder := (fin r).whereTrue (fun v=>B.rightColors v=B.target)
def keyOrder (e a : ℕ) := keys (packetCopies e a) a 64

def oldRow (v : TileLayout.OldVertices B.leftColors B.rightColors B.target) :=
  row (B.layout.retainedPorts B.leftColors B.rightColors lp rp lr rr B.target v)
    (Sum.elim (fun j=>ld j.val) (fun j=>rd j.val) v)

theorem leftData :
    retainedSide false (dir lp rp ld rd) B.tape a B.coord.val B.target.val=
      packed (fun j=>oldRow B lp rp ld rd lr rr (.inl ((leftOrder B).decode j))) := by
  let d := dir lp rp ld rd
  have dim : dimension false d=l := (EndpointMachine.fields e l r (side lp ld) (side rp rd)).2.1
  unfold retainedSide
  rw [show dimension false (dir lp rp ld rd)=l from dim]
  have take := DirectoryOrder.selected (fun v=>B.leftColors v=B.target) (ChildFrame.selected false B.tape B.coord.val B.target.val)
    (retained false d B.tape a B.coord.val B.target.val) B.vertexPred.1
  refine take.trans ?_
  apply congrArg (@packed (leftOrder B).size)
  funext j
  let v := (leftOrder B).decode j
  exact leftRow B lp rp ld rd v.val (fun edge hit=>(lr v.val edge hit).trans v.property)

theorem rightData :
    retainedSide true (dir lp rp ld rd) B.tape a B.coord.val B.target.val=
      packed (fun j=>oldRow B lp rp ld rd lr rr (.inr ((rightOrder B).decode j))) := by
  let d := dir lp rp ld rd
  have dim : dimension true d=r := (EndpointMachine.fields e l r (side lp ld) (side rp rd)).2.2.1
  unfold retainedSide
  rw [show dimension true (dir lp rp ld rd)=r from dim]
  have take := DirectoryOrder.selected (fun v=>B.rightColors v=B.target) (ChildFrame.selected true B.tape B.coord.val B.target.val)
    (retained true d B.tape a B.coord.val B.target.val) B.vertexPred.2
  refine take.trans ?_
  apply congrArg (@packed (rightOrder B).size)
  funext j
  let v := (rightOrder B).decode j
  exact rightRow B lp rp ld rd v.val (fun edge hit=>(rr v.val edge hit).trans v.property)

theorem keptSizes :
    let d := dir lp rp ld rd
    keptCount false d B.tape B.coord.val B.target.val=(leftOrder B).size ∧
      keptCount true d B.tape B.coord.val B.target.val=(rightOrder B).size := by
  have val := EndpointMachine.fields e l r (side lp ld) (side rp rd)
  have left : dimension false (dir lp rp ld rd)=l := val.2.1
  have right : dimension true (dir lp rp ld rd)=r := val.2.2.1
  dsimp only [keptCount]
  rw [left,right]
  exact ⟨DirectoryOrder.selectedSize _ _ B.vertexPred.1,DirectoryOrder.selectedSize _ _ B.vertexPred.2⟩

theorem packets (tags : Fin (keyOrder e a).size→List Bool) :
    arrayWords (keyOrder e a).size (packet (dir lp rp ld rd) B.tape (packed tags) a B.coord.val B.target.val)=
      side (fun j=>B.layout.packetPortList B.target ((keyOrder e a).decode j)) tags := by
  apply arrayEq
  intro j
  let k := (keyOrder e a).decode j
  have index : PlacementDigits.keyNumber k=j.val := congrArg Fin.val ((keyOrder e a).decode.symm_apply_apply j)
  have p := packetRow B lp rp ld rd k (packed tags)
  rw [index,show PackingPair.index j.val (packed tags)=tags j from PackingScore.atIndex tags j] at p
  exact p

/-- The retained vertices occupy their old order, first the left side then the right.
The new packet vertices occupy precisely the order of the explicit numerical key table. -/
def expected (tags : Fin (keyOrder e a).size→List Bool) :=
  let old := NetworkOrder.retained B.leftColors B.rightColors B.target
  envelope (B.layout.edgeCount B.target) old.size (keyOrder e a).size
    (packed (fun j=>oldRow B lp rp ld rd lr rr (old.decode j)))
    (side (fun j=>B.layout.packetPortList B.target ((keyOrder e a).decode j)) tags)

theorem correct (tags : Fin (keyOrder e a).size→List Bool) (room : packetCopies e a*4096^a*2^a≤3*e) :
    build (dir lp rp ld rd) B.tape (packed tags) a B.coord.val B.target.val=expected B lp rp ld rd lr rr tags := by
  have edges : EndpointMachine.edges (dir lp rp ld rd)=e := (EndpointMachine.fields e l r (side lp ld) (side rp rd)).1
  have counts := keptSizes B lp rp ld rd
  have keys : keyCount e a=(keyOrder e a).size :=
    min_eq_right ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a)).trans room)
  have old := DirectoryOrder.both (leftOrder B) (rightOrder B) (oldRow B lp rp ld rd lr rr)
  dsimp only [build]
  rw [edges,B.edgeCount,counts.1,counts.2,keys,leftData B lp rp ld rd lr rr,rightData B lp rp ld rd lr rr,←old,packets]
  rfl

end Ssc.D1.ChildShape


