-- Prove2me | Definitions.hex_c9.hex_16.Def_SscWordOrder
-- name    : SscWordOrder
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:22.421325+00:00
-- url     : https://prove2.me/theorems/c91636d5-2a96-5907-8601-f1bee576757a
-- title:
--   Order of the enumerated words
-- statement:
--   The reversed physical counter visits precisely the coefficient words in the lexicographic order used by the mathematical modulus search.

import Definitions.hex_40.hex_18.Def_SscWordSearch
import Definitions.hex_aa.hex_c9.Def_SscChunkChoice
import Definitions.hex_5b.hex_6e.Def_SscRingInverse

namespace Ssc.D1.WordOrder

open WordCode WordSearch

private theorem topBit (x : List Bool) (b : Bool) : bitsValue (x++[b])=bitsValue x+2^x.length*(if b then 1 else 0) := by
  induction x with
  | nil => simp [bitsValue]
  | cons a xs ih =>
    change (if a then 1 else 0)+2*bitsValue (xs++[b])=(if a then 1 else 0)+2*bitsValue xs+2^(xs.length+1)*(if b then 1 else 0)
    rw [ih,pow_succ]; ring

def rank {n} (w : Fin n→Bool) := bitsValue (List.ofFn w).reverse

theorem headRank {n} (b : Bool) (w : Fin n→Bool) :
    rank (Fin.cons b w)=rank w+2^n*(if b then 1 else 0) := by
  simp [rank,List.ofFn_succ,List.reverse_cons,topBit]

theorem ranks (n : ℕ) : (RingCode.bitWords n).map rank=List.range (2^n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [RingCode.bitWords,List.map_append,List.map_map,List.map_map]
    have lo : rank ∘ Fin.cons false=(rank (n:=n)) := funext (fun w=>by simp [Function.comp_def,headRank])
    have hi : rank ∘ Fin.cons true=(fun j=>2^n+j) ∘ (rank (n:=n)) := funext (fun w=>by simp [Function.comp_def,headRank,Nat.add_comm])
    rw [lo,hi,←List.map_map,ih,pow_succ,Nat.mul_two,List.range_add]

def enumeration : ℕ→List Bool→List (List Bool)
  | 0,_ => []
  | m+1,x => x.reverse::enumeration m (WordCounter.scan true x).1

private theorem forward (x : List Bool) (room : bitsValue x+1<2^x.length) :
    bitsValue (WordCounter.scan true x).1=bitsValue x+1 := by
  have a := WordCounter.value true x
  cases b : (WordCounter.scan true x).2 <;> simp [b] at a <;> omega

private theorem rangeWords (n m start : ℕ) (x : List Bool) (room : start+m≤2^n)
    (atStart : 0<m → x.length=n ∧ bitsValue x=start) :
    enumeration m x=(List.range' start m).map (fun j=>(ChunkChoice.digits n j).reverse) := by
  induction m generalizing x start with
  | zero => rfl
  | succ m ih =>
    obtain ⟨sx,val⟩ := atStart (by omega)
    have eq : x=ChunkChoice.digits n start := ChunkChoice.equalWord _ _
      (sx.trans (ChunkChoice.width ..).symm) (val.trans (ChunkChoice.decode n start (by omega)).symm)
    have tail_ := ih (start+1) (WordCounter.scan true x).1 (by omega) (fun pos=>
      ⟨(WordCounter.width ..).trans sx,(forward x (by rw [val,sx]; omega)).trans (by rw [val])⟩)
    rw [enumeration,List.range'_succ,List.map_cons,tail_,eq]

theorem all (n : ℕ) :
    enumeration (2^n) (List.replicate n false)=(RingCode.bitWords n).map List.ofFn := by
  rw [rangeWords n (2^n) 0 _ (by omega) (fun _=>⟨List.length_replicate,WordCounter.zeroValue n⟩)]
  rw [←List.range_eq_range',←ranks,List.map_map]
  apply List.map_congr_left
  intro w _
  have eq := ChunkChoice.reencode (List.ofFn w).reverse
  simp only [List.length_reverse,List.length_ofFn] at eq
  simpa only [Function.comp_apply,rank,eq,List.reverse_reverse]

theorem first (p : List Bool→List Bool→Bool) (env x old : List Bool) (count : ℕ) :
    scan p env count x old=(if old.headD false then old else
      ((enumeration count x).find? (fun z=>p z env)).elim old (fun z=>true::z)) := by
  induction count generalizing x old with
  | zero => cases h : old.headD false <;> rfl
  | succ count ih =>
    simp only [scan,enumeration,List.find?_cons]
    rw [ih]
    cases a : old.headD false <;> cases b : p x.reverse env <;>
      simp only [chooseWord,a,b,List.headD_cons,Bool.false_eq_true,if_false,if_true,Bool.true_eq,Option.elim_some]

theorem find (p : List Bool→List Bool→Bool) (e : ℕ) (env : List Bool) :
    scan p env (2^e) (List.replicate e false) []=
      ((RingCode.bitWords e).find? (fun w=>p (List.ofFn w) env)).elim [] (fun w=>true::List.ofFn w) := by
  rw [first,all,List.find?_map]
  simp only [Function.comp_def]
  cases h : (RingCode.bitWords e).find? (fun w=>p (List.ofFn w) env) <;> rfl

end Ssc.D1.WordOrder


