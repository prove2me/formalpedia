-- Prove2me | Definitions.hex_33.hex_e5.Def_SscTowerWords
-- name    : SscTowerWords
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:07:46.378463+00:00
-- url     : https://prove2.me/theorems/33e5a4be-62ba-59e7-bee7-efe71ad53adb
-- title:
--   Construct coefficient-tower words
-- statement:
--   Build the packed binary modulus, both coefficient widths, zero, one and the field count in polynomial time.

import Mathlib.Data.Nat.Bitwise
import Definitions.hex_5b.hex_80.Def_SscWordSequence
import Definitions.hex_07.hex_56.Def_SscWordSpread
import Definitions.hex_45.hex_65.Def_SscPacketFields
import Definitions.hex_9e.hex_d4.Def_SscCoefficientMachine
import Definitions.hex_e7.hex_f3.Def_SscPortTables

namespace Ssc.D1.TowerWords

open WordCode BinaryWord WordSequence

def plan : List (Instruction 12) := [
  ⟨zeros,3,1,1⟩,⟨zeros,4,0,0⟩,⟨zeros,5,2,2⟩,
  ⟨WordSpread.spread,6,0,3⟩,⟨broadcast,7,3,4⟩,⟨broadcast,8,7,5⟩,
  ⟨WordSpread.unit,9,0,0⟩,⟨WordSpread.spread,10,9,8⟩,⟨broadcast,11,4,5⟩]

def program := WordSequence.code plan

theorem polynomial : Resources.Poly program := WordSequence.poly plan

abbrev mask (w : ℕ) := List.replicate w false
def unitWord (w : ℕ) := WordSpread.field true (mask w)

structure Ready (raw : List Bool) (p ell : ℕ) (s : Store 12) : Prop where
  precision : s 3=mask p
  degree : s 4=mask raw.length
  order : s 5=mask ell
  modulus : s 6=raw.flatMap (fun b=>WordSpread.field b (mask p))
  row : s 7=mask (raw.length*p)
  zero : s 8=mask (ell*(raw.length*p))
  unit : s 10=unitWord (ell*(raw.length*p))
  count : s 11=mask (ell*raw.length)

private theorem zeroEval (x y : List Bool) : zeros.eval x y=mask x.length := rfl
private theorem timesEval (x y : List Bool) : broadcast.eval x y=copies x y.length := rfl
private theorem spreadEval (x y : List Bool) : WordSpread.spread.eval x y=x.flatMap (fun b=>WordSpread.field b y) := rfl
private theorem unitEval (x y : List Bool) : WordSpread.unit.eval x y=[true] := rfl

theorem run (s : Store 17) :
    let a := s ∘ port 12
    Ready (a 0) (a 1).length (a 2).length (program.proc.result s ∘ port 12) := by
  change Ready _ _ _ ((WordSequence.code plan).proc.result s ∘ port 12)
  rw [WordSequence.run]
  let a := s ∘ port 12
  let p := (a 1).length
  let n := (a 0).length
  let e := (a 2).length
  let row := copies (mask p) (mask n).length
  let zero := copies row (mask e).length
  have r : row=mask (n*p) := by simp only [row,mask,List.length_replicate,PacketFields.copyZeros]
  have z : zero=mask (e*(n*p)) := by simp only [zero,r,mask,List.length_replicate,PacketFields.copyZeros]
  refine ⟨rfl,rfl,rfl,rfl,r,z,?_,?_⟩
  · change [true].flatMap (fun b=>WordSpread.field b zero)=_
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,z]; rfl
  · change copies (mask n) (mask e).length=_
    simp only [mask,List.length_replicate,PacketFields.copyZeros]; rfl

private theorem unitAppend (w n : ℕ) (pos : 0<w) : unitWord w++mask n=unitWord (w+n) := by
  cases w with
  | zero => omega
  | succ w =>
    rw [Nat.succ_add]; unfold unitWord mask
    rw [List.replicate_succ,List.replicate_succ (n:=w+n)]
    change true::(List.replicate w false++List.replicate n false)=true::List.replicate (w+n) false
    rw [List.replicate_add]

theorem baseUnit (p : ℕ) : (TapeCodec.residue (p+1)).write 1=unitWord (p+1) := by
  have h : 1<2^(p+1) := Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide)
  letI : Fact (1<2^(p+1)) := ⟨h⟩
  have val : (1:ZMod (2^(p+1))).val=1 := ZMod.val_one _
  have high (i : Fin p) : (1:ℕ).testBit (i.val+1)=false :=
    Nat.testBit_eq_false_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide))
  simp [TapeCodec.residue,val,List.finRange_succ,List.map_map,Function.comp_def,high,unitWord,WordSpread.field,List.replicate_succ]

private theorem constantBits {A} (ops : RingCode A) (enc : A→List Bool) (w n : ℕ) (x : A)
    (zero : enc ops.zero=mask w) :
    Pointwise.words enc (RingCode.constantRow ops n x)=enc x++mask (n*w) := by
  have a : (RingCode.constantRow ops n x).toList=x::List.replicate n ops.zero := by
    simp [RingCode.constantRow,Vector.toList_ofFn,List.ofFn_succ]
  rw [Pointwise.words,a,List.flatMap_cons]
  congr 1
  clear a
  induction n with
  | zero => simp [mask]
  | succ n ih =>
    rw [List.replicate_succ,List.flatMap_cons,zero,ih,Nat.succ_mul,Nat.add_comm]
    exact (List.replicate_add ..).symm

theorem innerZero (d p : ℕ) : Pointwise.words (TapeCodec.residue p).write (Vector.replicate (d+1) (0:ZMod (2^p)))=mask ((d+1)*p) :=
  HornerRun.zerosPacked _ 0 _ _ (by simp [TapeCodec.residue,mask])

theorem blockZero {d k p : ℕ} (low : Vector (ZMod (2^p)) (d+1)) :
    (TapeCodec.block d k p).write (RingCode.tower (t:=k) p low).zero=mask ((k+1)*((d+1)*p)) :=
  HornerRun.zerosPacked _ _ _ _ (innerZero d p)

theorem blockUnit {d k p : ℕ} (low : Vector (ZMod (2^(p+1))) (d+1)) :
    (TapeCodec.block d k (p+1)).write (RingCode.towerScalar low 1)=unitWord ((k+1)*((d+1)*(p+1))) := by
  let base := (TapeCodec.residue (p+1)).write
  let inner := (RingCode.residues (p+1)).quotient low
  let row := RingCode.constantRow (RingCode.residues (p+1)) d 1
  let width := (d+1)*(p+1)
  have one : Pointwise.words base row=unitWord width := by
    rw [show Pointwise.words base row=base 1++mask (d*(p+1)) from
      constantBits (RingCode.residues (p+1)) base _ d 1 (by simp [base,RingCode.residues,TapeCodec.residue,mask]),
      show base 1=unitWord (p+1) from baseUnit p,unitAppend _ _ (by omega)]
    congr 1; dsimp only [width]; rw [Nat.succ_mul]; omega
  have z : Pointwise.words base inner.zero=mask width := innerZero d (p+1)
  change Pointwise.words (Pointwise.words base) (RingCode.constantRow inner k row)=_
  rw [constantBits inner _ _ k row z,one,unitAppend _ _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]
  congr 1; change width+k*width=(k+1)*width; rw [Nat.succ_mul,Nat.add_comm]

theorem modulus {n : ℕ} (p : ℕ) (word : Fin n→Bool) :
    Pointwise.words (TapeCodec.residue (p+1)).write (RingCode.bitVector word)=
      (List.ofFn word).flatMap (fun b=>WordSpread.field b (mask (p+1))) := by
  rw [Pointwise.wordList,List.ofFn_eq_map,List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  change (TapeCodec.residue (p+1)).write ((Vector.ofFn (fun j=>if word j then 1 else 0))[i.val])=_
  simp only [Vector.getElem_ofFn,Function.comp_apply]
  cases h : word i with
  | false => simp [h,TapeCodec.residue,mask,List.replicate_succ,WordSpread.field]
  | true => simpa [h,unitWord] using baseUnit p

end Ssc.D1.TowerWords


