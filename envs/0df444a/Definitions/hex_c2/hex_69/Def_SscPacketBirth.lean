-- Prove2me | Definitions.hex_c2.hex_69.Def_SscPacketBirth
-- name    : SscPacketBirth
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:20:11.376696+00:00
-- url     : https://prove2.me/theorems/c269d27a-81ed-5087-b08b-ea1b138d3a77
-- title:
--   Creation data and grouping coordinates
-- statement:
--   Connect numerical addresses, digits, groups and coefficients used by a packet writer with the corresponding finite objects of a recursive graph.

import Definitions.hex_63.hex_9b.Def_SscPacketWriter
import Definitions.hex_b9.hex_2b.Def_SscVertexRecords

namespace Ssc.D1.PacketBirth

open WordCode WordFunction ChildGeometry PacketWriter
open ModeCoordinates

structure Data (l r n a d k p : ℕ) where
  group : Group l r n a
  modulus : Fin (d+1)→Bool
  shift : Grid a
  point : SampleBlock d k (p+1)
  digit : group.layout.Addresses×Fin (p+1)→Fin (p+2)

namespace Data

variable {l r n a d k p : ℕ} (S : Data l r n a d k p)
abbrev B := S.group
abbrev L := PacketWeights.layout S.B.place S.B.coord
abbrev Key := Group.Key (e:=n) (a:=a)
variable (key : Key (n:=n) (a:=a))

def env : Env := ![List.ofFn S.modulus,natWord (p+1),natWord (k+1),(TapeCodec.block d k (p+1)).write S.point,
  S.B.tape,natWord (2^a),natWord a,natWord S.B.coord.val,natWord S.shift.val,natWord n,natWord S.B.target.val,
  natWord (PlacementDigits.keyNumber key),natWord (2^(S.B.coord.val+1)),
  PacketModeMachine.exponentTape S.B.place S.B.coord (p+1) S.digit]

abbrev low := RingCode.bitVector (p:=p+1) S.modulus
abbrev ops := RingCode.tower (t:=k) (p+1) S.low
abbrev scalar := RingCode.towerScalar (t:=k) S.low
abbrev enc := (TapeCodec.block d k (p+1)).write
abbrev W := S.L.matrixCode S.ops (p+1) S.scalar S.shift S.point
abbrev Q := S.L.rowCode S.ops (p+1) S.scalar (fun j : ℤ=>S.scalar (j:ZMod (2^(p+1)))) S.shift S.point
noncomputable abbrev β := code S.L S.digit
noncomputable abbrev ins := orderedIn S.L (p+1) S.B.target key
noncomputable abbrev outs := orderedOut S.L (p+1) S.B.target key
abbrev index (o : Bool) := PacketModeMachine.localIndex S.B.place S.B.coord S.B.target key (p+1) o
abbrev coord (o : Bool) (j : Fin (localOrder S.L o (p+1) S.B.target key).size) :=
  ((localOrder S.L o (p+1) S.B.target key).decode j).val
noncomputable def table := S.L.storePacket S.ops (fun j=>S.scalar (j:ZMod (2^(p+1)))) S.W S.Q S.B.target key S.β (S.ins key) (S.outs key)
noncomputable def record (l₀ r₀ : ℕ) : VertexRecord l₀ r₀ d k := .packet (p+1) _ (S.table key)

theorem fields :
    (prec (S.env key)=p+1 ∧ levels (S.env key)=k+1 ∧ half (S.env key)=2^a ∧ dims (S.env key)=a ∧
    phase (S.env key)=S.B.coord.val ∧ PacketWriter.shift (S.env key)=S.shift.val ∧ edges (S.env key)=n ∧
    PacketWriter.group (S.env key)=S.B.target.val ∧ PacketWriter.key (S.env key)=PlacementDigits.keyNumber key ∧
    span (S.env key)=2^(S.B.coord.val+1)) := by
  repeat' constructor
  all_goals exact lengthNat _

theorem indices (o : Bool) : modes o (S.env key)=
    (List.finRange (localOrder S.L o (p+1) S.B.target key).size).map (S.index key o) := by
  unfold modes
  obtain ⟨q,_,_,a',i,_,_,g,h,sz⟩ := S.fields key
  rw [q,a',i,g,h,sz]
  exact (PacketModeMachine.order S.B.place S.B.coord S.B.target key (p+1) o).symm

theorem coordinates (o : Bool) (j : Fin (localOrder S.L o (p+1) S.B.target key).size) :
    S.index key o j/(p+1)=(S.coord key o j).1.val ∧ S.index key o j%(p+1)=(S.coord key o j).2.val := by
  let pair := PacketModeMachine.pairs S.B.coord (p+1)
  let z := S.coord key o j
  have h := pair.decode.apply_symm_apply z
  exact ⟨congrArg (fun z=>z.1.val) h,congrArg (fun z=>z.2.val) h⟩

theorem digitAt (o : Bool) (j : Fin (localOrder S.L o (p+1) S.B.target key).size) :
    exponent (S.env key) (S.index key o j)=(S.digit ((key,(S.coord key o j).1),(S.coord key o j).2)).val := by
  obtain ⟨q,_,_,_,_,_,_,_,h,sz⟩ := S.fields key
  rw [exponent,h,sz,q]
  exact PacketModeMachine.read S.B.place S.B.coord key (p+1) S.digit _ _

theorem inAddress (j : Fin (localOrder S.L false (p+1) S.B.target key).size) :
    let v := (S.ins key j).val
    S.L.address S.B.target v.1 v.2=((key,(S.coord key false j).1),(S.coord key false j).2) := by
  have read := readIn S.L (S.ins key j)
  have eq : inputs S.L (p+1) S.B.target key (S.ins key j)=(localOrder S.L false (p+1) S.B.target key).decode j :=
    (inputs S.L (p+1) S.B.target key).apply_symm_apply _
  simpa only [eq] using read

theorem outAddress (j : Fin (localOrder S.L true (p+1) S.B.target key).size) :
    let v := (S.outs key j).val
    S.L.address v.1 S.B.target v.2=((key,(S.coord key true j).1),(S.coord key true j).2) := by
  have read := readOut S.L (S.outs key j)
  have eq : outputs S.L (p+1) S.B.target key (S.outs key j)=(localOrder S.L true (p+1) S.B.target key).decode j :=
    (outputs S.L (p+1) S.B.target key).apply_symm_apply _
  simpa only [eq] using read

theorem side (col : Bool) (j : Fin n) : inGroup col (S.env key) j.val=true ↔
    (if col then S.L.colSide j else S.L.rowSide j)=S.B.target := by
  obtain ⟨_,_,_,a',i,_,_,g,_,_⟩ := S.fields key
  unfold inGroup
  rw [a',i,g]
  cases col
  · exact (S.B.sidePred j).1
  · exact (S.B.sidePred j).2

theorem address (col : Bool) (j : ℕ) : addr col (S.env key) j=
    PacketPortMachine.port col S.B.tape a S.B.coord.val S.B.target.val n (PlacementDigits.keyNumber key) j := by
  obtain ⟨_,_,_,a',i,_,n',g,h,_⟩ := S.fields key
  rw [addr,a',i,g,n',h]; rfl

theorem zeroExact : zero (S.env key)=enc (d:=d) (k:=k) (p:=p) S.ops.zero := by
  obtain ⟨q,k',_⟩ := S.fields key
  rw [zero,q,k']
  exact PacketWeights.zeroValue S.modulus

theorem matrixExact (sound : TowerFunction.Sound) (odd : PacketWeights.Integral a) (e j : Fin n) :
    matrix (S.env key) e.val j.val=enc (d:=d) (k:=k) (p:=p) (S.W e j) := by
  obtain ⟨q,k',half',_,_,h,_,_,_,_⟩ := S.fields key
  rw [matrix,q,k',half',h]
  exact PacketWeights.matrixValue S.B.colors S.B.place S.B.coord sound odd S.modulus S.shift S.point e j

theorem crossingExact (sound : TowerFunction.Sound) (odd : PacketWeights.Integral a) (e : Fin n)
    (j : Fin (localOrder S.L false (p+1) S.B.target key).size) :
    let v := S.L.address S.B.target (S.ins key j).val.1 (S.ins key j).val.2
    crossing (S.env key) e.val (S.index key false j)=enc (d:=d) (k:=k) (p:=p) (S.Q e v.1 v.2.val) := by
  dsimp only
  obtain ⟨q,k',half',a',i,h,_,_,key',_⟩ := S.fields key
  rw [crossing,q,k',half',a',i,h,key',(S.coordinates key false j).1,(S.coordinates key false j).2,S.inAddress]
  exact PacketWeights.crossingValue S.B.colors S.B.place S.B.coord sound odd S.modulus S.shift S.point e
    (key,(S.coord key false j).1) (S.coord key false j).2.val

theorem momentExact (j : Fin (localOrder S.L true (p+1) S.B.target key).size) (e : Fin n) :
    let z := S.L.address (S.outs key j).val.1 S.B.target (S.outs key j).val.2
    moment (S.env key) (S.index key true j) e.val=enc (d:=d) (k:=k) (p:=p)
      (if e∈tileEdges S.B.place S.B.coord.val z.1 then S.scalar (((S.B.place e).2.val/2^(S.B.coord.val+1))^z.2.val:ℕ) else S.ops.zero) := by
  dsimp only
  obtain ⟨q,k',_,_,_,_,_,_,key',sz⟩ := S.fields key
  rw [moment,q,k',sz,key',(S.coordinates key true j).1,(S.coordinates key true j).2,S.outAddress]
  exact PacketScalarMachine.sourceCorrect (p:=p) (k:=k) S.B.colors S.B.place S.B.coord S.modulus e
    (key,(S.coord key true j).1) (S.coord key true j).2.val

end Data
end Ssc.D1.PacketBirth


