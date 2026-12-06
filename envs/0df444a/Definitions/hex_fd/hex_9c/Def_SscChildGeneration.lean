-- Prove2me | Definitions.hex_fd.hex_9c.Def_SscChildGeneration
-- name    : SscChildGeneration
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:20:59.169974+00:00
-- url     : https://prove2.me/theorems/fd9c70c6-a380-5c66-8d99-942cf5ea9578
-- title:
--   Constructing every group child from its parent
-- statement:
--   Enumerate packet keys, construct each complete vertex record, and attach all records to the reindexed edges of a child network.

import Definitions.hex_d8.hex_bf.Def_SscPacketBirthBytes
import Definitions.hex_fc.hex_13.Def_SscChildFrameMachine

namespace Ssc.D1.ChildGeneration

open WordCode WordFunction WordRecords PacketWriter

def withKey (u : Env) (k : ℕ) : Env := Function.update u (11:Fin 14) (natWord k)

def replaceKey {n : ℕ} {k : Store n→ℕ} (R : Readers n) (K : Number k) : Readers n :=
  ⟨fun s=>withKey (R.words s) (k s),fun j=>by
    by_cases h : j=11
    · subst j; exact K.convert (fun s=>by rw [withKey,Function.update_self])
    · exact (R.builds j).convert (fun s=>by rw [withKey,Function.update_of_ne h])⟩

def tags (u : Env) := arrayWords (ChildFrame.keyCount (edges u) (dims u)) (fun j=>contents (withKey u j))
def stage (dir : List Bool) (u : Env) := ChildFrame.build dir (layout u) (tags u) (dims u) (phase u) (group u)

noncomputable def genTags {n} (R : Readers n) (sound : BinaryMagnitude.Sound) : Routine (fun s=>tags (R.words s)) :=
  let sub := replaceKey (expand R) (size (argument (0:Fin (n+1))))
  (writeArray (PacketWriter.build sub sound) (ChildFrame.numKeys (field R 9) (field R 6))).convert (fun s=>by
    simp only [sub,tags,replaceKey,expand,Fin.tail_cons,Fin.cons_zero,lengthNat,edges,dims])

noncomputable def generate {n} {d : Store n→List Bool} (D : Routine d) (R : Readers n) (sound : BinaryMagnitude.Sound) :
    Routine (fun s=>stage (d s) (R.words s)) :=
  ChildFrame.writeFrame D (R.builds 4) (genTags R sound) (field R 6) (field R 7) (field R 10)

def request (dir : List Bool) (u : Env) := framed dir (packed u)
def raw (x : List Bool) : Env := fun j=>PackingPair.index j.val (rest x)
def run (x : List Bool) := stage (start x) (raw x)

noncomputable def machine (sound : BinaryMagnitude.Sound) : Routine (fun s : Store 1=>run (s 0)) :=
  let x := argument (0:Fin 1)
  let R : Readers 1 := ⟨fun s=>raw (s 0),fun j=>selectWord (tailWords x) (constant j.val)⟩
  generate (firstWord x) R sound

theorem decode (dir : List Bool) (u : Env) : run (request dir u)=stage dir u := by
  have all : raw (request dir u)=u := by
    funext i
    rw [raw,request,(split ..).2]
    exact PackingScore.atIndex u i
  rw [run,all,request,(split ..).1]

variable {l r n a d k p : ℕ} (S : PacketBirth.Data l r n a d k p)

def base : Env := ![List.ofFn S.modulus,natWord (p+1),natWord (k+1),(TapeCodec.block d k (p+1)).write S.point,
  S.B.tape,natWord (2^a),natWord a,natWord S.B.coord.val,natWord S.shift.val,natWord n,natWord S.B.target.val,
  [],natWord (2^(S.B.coord.val+1)),PacketModeMachine.exponentTape S.B.place S.B.coord (p+1) S.digit]

theorem setKey (key : ChildGeometry.Group.Key (e:=n) (a:=a)) :
    withKey (base S) (PlacementDigits.keyNumber key)=S.env key := by
  funext j
  fin_cases j <;> rfl

noncomputable def labels (i : Fin (ChildShape.keyOrder n a).size) :=
  (S.record ((ChildShape.keyOrder n a).decode i) l r).write

theorem tagsExact (sound : TowerFunction.Sound) (odd : PacketWeights.Integral a) (room : packetCopies n a*4096^a*2^a≤3*n) :
    tags (base S)=packed (labels S) := by
  have count : ChildFrame.keyCount n a=(ChildShape.keyOrder n a).size :=
    min_eq_right ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a)).trans room)
  change arrayWords (ChildFrame.keyCount (natWord n).length (natWord a).length) _=_
  rw [lengthNat,lengthNat,count]
  apply arrayEq
  intro j
  let key := (ChildShape.keyOrder n a).decode j
  have idx : PlacementDigits.keyNumber key=j.val := congrArg Fin.val ((ChildShape.keyOrder n a).decode.symm_apply_apply j)
  rw [←idx,setKey]
  exact S.bytes key sound odd l r

theorem result (sound : TowerFunction.Sound) (odd : PacketWeights.Integral a)
    (lp : Fin l→List (Fin n)) (rp : Fin r→List (Fin n)) (ld : Fin l→List Bool) (rd : Fin r→List Bool)
    (lr : ∀v,∀j∈lp v,S.L.rowSide j=S.B.leftColors v) (rr : ∀v,∀j∈rp v,S.L.colSide j=S.B.rightColors v)
    (room : packetCopies n a*4096^a*2^a≤3*n) :
    run (request (ChildRows.dir lp rp ld rd) (base S))=ChildShape.expected S.B lp rp ld rd lr rr (labels S) := by
  rw [decode,stage,tagsExact S sound odd room]
  change ChildFrame.build _ S.B.tape _ (natWord a).length (natWord S.B.coord.val).length (natWord S.B.target.val).length=_
  rw [lengthNat,lengthNat,lengthNat]
  exact ChildShape.correct S.B lp rp ld rd lr rr _ room

end Ssc.D1.ChildGeneration


