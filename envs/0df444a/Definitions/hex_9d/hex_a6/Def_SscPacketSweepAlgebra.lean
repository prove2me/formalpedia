-- Prove2me | Definitions.hex_9d.hex_a6.Def_SscPacketSweepAlgebra
-- name    : SscPacketSweepAlgebra
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:07:34.931875+00:00
-- url     : https://prove2.me/theorems/9da69262-e312-503c-bb64-a6e5492c1858
-- title:
--   Algebra of compatible choices
-- statement:
--   The signed products of valid assignments compute the target coefficient.

import Definitions.hex_5f.hex_03.Def_SscPacketSweep

namespace Ssc.D1.PacketSweep

open WordCode PacketTerm

def accepted (xs : List ℕ) : Bool := xs.all (· == 0)

def score {A} (ops : RingCode A) (s : List ℕ×A) : A := if accepted s.1 then s.2 else ops.zero

def lowerTarget {m} (t : Fin m→ℕ) (i : Fin m) (j : Fin m) := if j=i then t j-1 else t j

def readPair {A m R} (ops : RingCode A) (one : A) (bits : List Bool) (read : A→R) (r : PacketRow A m) : R×(Fin m→R) :=
  let y := ops.readRow one bits r
  (read y.1,fun i=>read (y.2.get i))

def reference {A m R} [CommRing R] (ops : RingCode A) (one : A) (bits : List Bool) (read : A→R) :
    List (PacketRow A m × List Bool)→(Fin m→ℕ)→R
  | [],t => if ∀i,t i=0 then 1 else 0
  | (row,word)::rest,t =>
    let r := readPair ops one bits read row
    match bitsValue word with
    | 0 => r.1*reference ops one bits read rest t
    | j+1 => if h : j<m then
        let i : Fin m := ⟨j,h⟩
        if t i=0 then 0 else r.2 i*reference ops one bits read rest (lowerTarget t i)
      else 0

theorem acceptedOfFn {m} (t : Fin m→ℕ) : accepted (List.ofFn t)=decide (∀i,t i=0) := by
  apply Bool.eq_iff_iff.mpr
  simp [accepted,List.all_eq_true]

theorem sumLengths (xs : List ℕ) : (TargetDebit.encoding xs).length=xs.length+xs.sum := by
  induction xs with
  | nil => rfl
  | cons n xs ih => simp [TargetDebit.encodeCons, TapeCodec.natural,ih]; omega

theorem acceptByLength (xs : List ℕ) (m : ℕ) (h : xs.length=m) :
    (TargetDebit.encoding xs).drop m=[] ↔ accepted xs=true := by
  subst m
  rw [List.drop_eq_nil_iff,sumLengths]
  apply (show xs.length+xs.sum≤xs.length ↔ xs.sum=0 by omega).trans
  induction xs with
  | nil => simp [accepted]
  | cons n xs ih => simp_all [accepted,List.all_eq_true]

theorem zeroStep {A m} (ops : RingCode A) (one : A) (bits : List Bool) (t : Fin m→ℕ) (acc : A)
    (r : PacketRow A m) (word : List Bool) (h : bitsValue word=0) :
    PacketTerm.update ops one bits (List.ofFn t,acc) (r,word)=
      (List.ofFn t,ops.mul acc (ops.readRow one bits r).1) := by
  simp [PacketTerm.update,h,PacketDigit.pay,PacketDigit.termIndex,PacketTerm.pick,PacketRowMachine.component]

theorem modeStep {A m} (ops : RingCode A) (one : A) (bits : List Bool) (t : Fin m→ℕ) (acc : A)
    (r : PacketRow A m) (word : List Bool) (i : Fin m) (h : bitsValue word=i.val+1) :
    PacketTerm.update ops one bits (List.ofFn t,acc) (r,word)=
      (List.ofFn (lowerTarget t i),if t i=0 then ops.zero else ops.mul acc ((ops.readRow one bits r).2.get i)) := by
  have lim : i.val+1≤m+1 := by have := i.isLt; omega
  have yes : 0< i.val+1 ∧ i.val+1≤m := by have := i.isLt; omega
  have pick_ : pick m (i.val+1)=some i := by simp [pick,yes]
  have paid : PacketDigit.pay (List.ofFn t) (i.val+1)=(List.ofFn (lowerTarget t i),decide (0<t i)) := lowerList t i
  by_cases a : t i=0
  · simp [PacketTerm.update,h,Nat.min_eq_right lim,PacketDigit.termIndex,paid,a]
  · have pos : 0<t i := by omega
    simp [PacketTerm.update,h,Nat.min_eq_right lim,PacketDigit.termIndex,paid,pos,a,pick_,PacketRowMachine.component]

theorem invalidStep {A m} (ops : RingCode A) (one : A) (bits : List Bool) (t : Fin m→ℕ) (acc : A)
    (r : PacketRow A m) (word : List Bool) (h : m+1≤bitsValue word) :
    PacketTerm.update ops one bits (List.ofFn t,acc) (r,word)=(List.ofFn t,ops.zero) := by
  have fail := outside (List.ofFn t) m (by simp)
  simp [PacketTerm.update,Nat.min_eq_left h,PacketDigit.pay,fail]

theorem agrees {A m R} [CommRing R] (ops : RingCode A) (one : A) (bits : List Bool) (read : A→R) (algebra : ops.Correct read)
    (pairs : List (PacketRow A m × List Bool)) (t : Fin m→ℕ) (acc : A) :
    read (score ops (value ops one bits (List.ofFn t,acc) pairs))=
      read acc*reference ops one bits read pairs t := by
  induction pairs generalizing t acc with
  | nil =>
    by_cases h : ∀i,t i=0 <;> simp [score,value,reference,acceptedOfFn,h,algebra.1]
  | cons x xs ih =>
    obtain ⟨r,word⟩ := x
    change read (score ops (value ops one bits (PacketTerm.update ops one bits (List.ofFn t,acc) (r,word)) xs))=_
    cases d : bitsValue word with
    | zero =>
      rw [zeroStep ops one bits t acc r word d,ih]
      simp [reference,d,readPair,algebra.2.2.2,mul_assoc]
    | succ j =>
      by_cases hj : j<m
      · let i : Fin m := ⟨j,hj⟩
        have eq : bitsValue word=i.val+1 := d
        rw [modeStep ops one bits t acc r word i eq]
        by_cases zero : t i=0
        · rw [if_pos zero,ih,algebra.1,zero_mul]; simp [reference,d,hj,show t ⟨j,hj⟩=0 from zero]
        · rw [if_neg zero,ih,algebra.2.2.2]
          simp [reference,d,hj,show t ⟨j,hj⟩≠0 from zero,readPair,i,mul_assoc]
      · rw [invalidStep ops one bits t acc r word (by omega),ih,algebra.1,zero_mul]
        simp [reference,d,hj]

end Ssc.D1.PacketSweep


