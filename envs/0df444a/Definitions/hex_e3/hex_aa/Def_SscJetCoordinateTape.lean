-- Prove2me | Definitions.hex_e3.hex_aa.Def_SscJetCoordinateTape
-- name    : SscJetCoordinateTape
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:16:20.620223+00:00
-- url     : https://prove2.me/theorems/e3aa625b-4895-56f6-98df-6a41597ed4bf
-- title:
--   Read individual coordinates in a packed grid jet
-- statement:
--   Nested fixed-width reads extract the requested truncated-polynomial coefficient and extension-field coordinate, giving zero beyond the end of the interpolant.

import Definitions.hex_52.hex_5d.Def_SscHermiteCoordinate
import Definitions.hex_33.hex_e5.Def_SscTowerWords

namespace Ssc.D1.JetCoordinateTape

open WordCode WordFunction WordRecords

def window (w i : ℕ) (raw : List Bool) := WordChunk.padded w (raw.drop (i*w))

theorem padZeros (w n : ℕ) : WordChunk.padded w (List.replicate n false)=List.replicate w false := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => cases n <;> simp [WordChunk.padded,List.replicate_succ,ih,show WordChunk.padded w []=List.replicate w false from ih 0]

theorem zeroWindow (w i n : ℕ) : window w i (List.replicate n false)=List.replicate w false := by
  simp only [window,List.drop_replicate,padZeros]

theorem readList {A : Type} (enc : A→List Bool) (w : ℕ) (fixed : ∀a,(enc a).length=w) (xs : List A) (i : ℕ) :
    window w i (xs.flatMap enc)=(xs[i]?.map enc).getD (List.replicate w false) := by
  induction xs generalizing i with
  | nil => simpa only [List.replicate_zero,List.flatMap_nil,List.getElem?_nil,Option.map_none,Option.getD_none] using zeroWindow w i 0
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons,window,Nat.zero_mul,List.drop_zero,List.getElem?_cons_zero,Option.map_some,Option.getD_some]
      rw [←fixed x,WordChunk.readPrefix]
    | succ i =>
      rw [List.flatMap_cons,List.getElem?_cons_succ]
      change WordChunk.padded w ((enc x++xs.flatMap enc).drop ((i+1)*w))=_
      rw [show (i+1)*w=(enc x).length+i*w by rw [fixed,Nat.succ_mul,Nat.add_comm],←List.drop_drop,List.drop_append_length]
      exact ih i

theorem readVec {A : Type} (enc : A→List Bool) (w : ℕ) (fixed : ∀a,(enc a).length=w)
    {n : ℕ} (v : Vector A n) (i : Fin n) : window w i.val (Pointwise.words enc v)=enc (v.get i) := by
  rw [Pointwise.words,readList enc w fixed,List.getElem?_eq_getElem (by simpa only [Vector.length_toList] using i.isLt)]
  rfl

def part (e l p j i b : ℕ) (raw : List Bool) :=
  window p i (window (e*p) j (window (l*(e*p)) b raw))

def coord {d k p : ℕ} (xs : List (SampleBlock d k p)) (j : Fin (k+1)) (i : Fin (d+1)) (b : ℕ) : ZMod (2^p) :=
  (xs[b]?.map (fun z=>(z.get j).get i)).getD 0

theorem selected {d k p : ℕ} (xs : List (SampleBlock d k p)) (j : Fin (k+1)) (i : Fin (d+1)) (b : ℕ) :
    part (d+1) (k+1) p j.val i.val b (xs.flatMap (TapeCodec.block d k p).write)=ResidueFunction.write p (coord xs j i b) := by
  let base := (TapeCodec.residue p).write
  let ext := Pointwise.words (n:=d+1) base
  have size (z : ZMod (2^p)) : (base z).length=p := by simp [base,TapeCodec.residue]
  have extSize (v : Vector (ZMod (2^p)) (d+1)) : (ext v).length=(d+1)*p := Pointwise.length base size v
  have blockSize (v : SampleBlock d k p) : ((TapeCodec.block d k p).write v).length=(k+1)*((d+1)*p) :=
    Pointwise.length ext extSize v
  rw [part,readList _ _ blockSize,coord]
  cases h : xs[b]? with
  | none => simp [zeroWindow,ResidueFunction.write,TapeCodec.residue]
  | some z =>
    change window p i.val (window ((d+1)*p) j.val (Pointwise.words ext z))=base ((z.get j).get i)
    rw [readVec ext _ extSize,readVec base _ size]

variable {n : ℕ} {w i e l p j b : Store n→ℕ} {x : Store n→List Bool}
def takeWindow (W : Number w) (I : Number i) (X : Routine x) : Routine (fun s=>window (w s) (i s) (x s)) :=
  BinaryMagnitude.pad (BinaryMagnitude.skip X (times I W)) W

def partWord (E : Number e) (L : Number l) (P : Number p) (J : Number j) (I : Number i) (B : Number b) (X : Routine x) :
    Routine (fun s=>part (e s) (l s) (p s) (j s) (i s) (b s) (x s)) :=
  takeWindow P I (takeWindow (times E P) J (takeWindow (times L (times E P)) B X))

def rowRecord {d k p : ℕ} (xs : List (SampleBlock d k p)) :=
  framed (natWord p) (xs.flatMap (TapeCodec.block d k p).write)

def coefficients (e l j i order : ℕ) (row : List Bool) := CoefficientList.emit order
  (fun b=>part e l (start row).length j i b (rest row))

noncomputable def emit {m} {v : Store (m+1)→List Bool} {order : Store m→ℕ} (V : Routine v) (D : Number order) :
    Routine (fun s=>CoefficientList.emit (order s) (fun b=>v (Fin.cons (natWord b) s))) :=
  @framedWord m (fun s=>natWord (order s)) (fun s=>arrayWords (order s) (fun b=>v (Fin.cons (natWord b) s))) D (writeArray V D)

noncomputable def coefficientWord {order : Store n→ℕ} (E : Number e) (L : Number l) (J : Number j) (I : Number i)
    (O : Number order) (X : Routine x) : Routine (fun s=>coefficients (e s) (l s) (j s) (i s) (order s) (x s)) := by
  let v := partWord (lift E) (lift L) (lift (size (firstWord X))) (lift J) (lift I) (size (argument (0:Fin (n+1)))) (lift (tailWords X))
  apply (emit v O).convert; intro s
  simp only [Fin.tail_cons,Fin.cons_zero,lengthNat,coefficients]

theorem lookupEmit (N : ℕ) (f : ℕ→List Bool) (i : ℕ) (hi : i<N) :
    CoefficientList.field (CoefficientList.emit N f) i=f i := by
  let xs := (List.range N).map f
  have len : xs.length=N := by simp [xs]
  have eq : CoefficientList.emit N f=CoefficientList.table id xs := by
    conv_lhs => arg 1; rw [←len]
    apply CoefficientList.exactTable; intro j; simp [xs]
  rw [eq,HermiteCoordinate.fieldRange N f i hi]

theorem getCoeff {d k p : ℕ} (xs : List (SampleBlock d k p)) (j : Fin (k+1)) (i : Fin (d+1)) (order b : ℕ) (hb : b<order) :
    bitsValue (CoefficientList.field (coefficients (d+1) (k+1) j.val i.val order (rowRecord xs)) b)=(coord xs j i b).val := by
  rw [coefficients,lookupEmit _ _ _ hb,rowRecord,(split ..).1,(split ..).2,lengthNat,selected]
  exact BinaryMagnitude.valueEncoding _ _

end Ssc.D1.JetCoordinateTape


