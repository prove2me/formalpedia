-- Prove2me | Definitions.hex_aa.hex_c9.Def_SscChunkChoice
-- name    : SscChunkChoice
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:11.494049+00:00
-- url     : https://prove2.me/theorems/aac98d20-4d11-582f-833f-dfb1bf14b241
-- title:
--   Fixed-width packet choices
-- statement:
--   Bit strings of fixed-width digits encode all assignments of packet row terms.

import Definitions.hex_c4.hex_69.Def_SscPacketWords
import Definitions.hex_3d.hex_eb.Def_SscWordCounter
import Mathlib.Data.Fintype.EquivFin

namespace Ssc.D1.ChunkChoice

def digits (w n : ℕ) := (List.finRange w).map (fun i=>n.testBit i.val)

@[simp] theorem width (w n : ℕ) : (digits w n).length=w := by simp [digits]

theorem decode (w n : ℕ) (small : n<2^w) : bitsValue (digits w n)=n := by
  induction w generalizing n with
  | zero => have z : n=0 := by simpa using small
            simp [digits,z,bitsValue]
  | succ w ih =>
    have limit : n/2<2^w := by rw [pow_succ] at small; omega
    rw [digits,List.finRange_succ,List.map_cons,List.map_map]
    change (if n.testBit 0 then 1 else 0)+2*bitsValue ((List.finRange w).map (fun i=>n.testBit (i.val+1)))=n
    simp only [Nat.testBit_succ,show bitsValue ((List.finRange w).map (fun i=> (n/2).testBit i.val))=n/2 from ih _ limit,
      Nat.testBit_zero,decide_eq_true_eq]; split <;> omega

theorem equalWord (x y : List Bool) (len : x.length=y.length) (val : bitsValue x=bitsValue y) : x=y := by
  induction x generalizing y with
  | nil => simpa using len.symm
  | cons b bs ih =>
    cases y with
    | nil => simp at len
    | cons c cs =>
      have l : bs.length=cs.length := by simpa using len
      change (if b then 1 else 0)+2*bitsValue bs=(if c then 1 else 0)+2*bitsValue cs at val
      cases b <;> cases c <;> simp at val <;> first | exact congrArg _ (ih cs l (by omega)) | omega

theorem reencode (xs : List Bool) : digits xs.length (bitsValue xs)=xs :=
  equalWord _ _ (width ..) (decode _ _ (WordCode.WordCounter.below xs))

def chunks {r w} (f : Fin r→Fin (2^w)) := (List.finRange r).flatMap (fun i=>digits w (f i).val)

theorem chunksHead {r w} (f : Fin (r+1)→Fin (2^w)) :
    chunks f=digits w (f 0).val++chunks (fun i=>f i.succ) := by
  simp [chunks,List.finRange_succ,List.flatMap_map]

theorem chunksLength {r w} (f : Fin r→Fin (2^w)) : (chunks f).length=r*w := by
  induction r with
  | zero => simp [chunks]
  | succ r ih => rw [chunksHead,List.length_append,width,ih,Nat.succ_mul,Nat.add_comm]

def field (w i : ℕ) (x : List Bool) := (x.drop (i*w)).take w

theorem fields {r w} (f : Fin r→Fin (2^w)) (i : Fin r) : field w i.val (chunks f)=digits w (f i).val := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    refine Fin.cases ?_ (fun j=>?_) i
    · rw [chunksHead]
      have take (x y : List Bool) (n : ℕ) (sz : x.length=n) : (x++y).take n=x := by rw [←sz,List.take_left]
      change ((digits w (f 0).val++_).drop (0*w)).take w=_
      rw [Nat.zero_mul,List.drop_zero]; exact take _ _ _ (width ..)
    · rw [chunksHead]
      have split (x y : List Bool) (n : ℕ) : (x++y).drop (x.length+n)=y.drop n := by rw [←List.drop_drop,List.drop_append_length]
      change ((digits w (f 0).val++chunks (fun z=>f z.succ)).drop ((j.val+1)*w)).take w=_
      rw [show (j.val+1)*w=(digits w (f 0).val).length+j.val*w by rw [width,Nat.succ_mul,Nat.add_comm],split]
      exact ih (fun z=>f z.succ) j

def rank {r w} (f : Fin r→Fin (2^w)) : Fin (2^(r*w)) :=
  ⟨bitsValue (chunks f),by simpa only [chunksLength] using WordCode.WordCounter.below (chunks f)⟩

theorem rankInj (r w : ℕ) : Function.Injective (@rank r w) := by
  intro a b h
  have same := equalWord (chunks a) (chunks b) ((chunksLength a).trans (chunksLength b).symm) (congrArg Fin.val h)
  funext i; apply Fin.ext
  have f := congrArg (fun xs=>bitsValue (field w i.val xs)) same
  simpa only [fields,decode _ _ (a i).isLt,decode _ _ (b i).isLt] using f

noncomputable def ranks (r w : ℕ) : (Fin r→Fin (2^w)) ≃ Fin (2^(r*w)) :=
  Equiv.ofBijective rank ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨rankInj r w,by simp [←pow_mul,Nat.mul_comm]⟩)

def read {r m} (w : ℕ) (xs : List Bool) : Option (Fin r→Fin (m+1)) :=
  if h : ∀ i : Fin r,bitsValue (field w i.val xs)<m+1
  then some (fun i=>⟨_,h i⟩) else none

theorem readChunks {r m w} (f : Fin r→Fin (2^w)) :
    read (r:=r) (m:=m) w (chunks f) =
      if h : ∀ i,(f i).val<m+1 then some (fun i=>⟨(f i).val,h i⟩) else none := by
  have number (i : Fin r) : bitsValue (field w i.val (chunks f))=(f i).val := (congrArg bitsValue (fields f i)).trans (decode _ _ (f i).isLt)
  simp only [read,number]

end Ssc.D1.ChunkChoice


