-- Prove2me | Definitions.hex_51.hex_96.Def_SscPacketDigit
-- name    : SscPacketDigit
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:05:37.12086+00:00
-- url     : https://prove2.me/theorems/5196b860-43fa-5581-bcc0-3f70cf176152
-- title:
--   Select a packet term
-- statement:
--   A bounded index reader selects a mode and debits the remaining exponent.

import Definitions.hex_be.hex_8b.Def_SscTargetDebitRun
import Definitions.hex_b6.hex_ff.Def_SscBoundedIndexRun

namespace Ssc.WordCode.PacketDigit

open Block Resources

def chunkSlots : Fin 5 ↪ Fin 24 := ⟨![0,1,5,6,7],by decide⟩
def numberSlots : Fin 8 ↪ Fin 24 := ⟨![5,4,16,6,7,8,9,10],by decide⟩
def debitSlots : Fin 6 ↪ Fin 24 := ⟨![2,11,12,13,14,15],by decide⟩

def takeDigit := Allocation.place chunkSlots WordChunk.program
def decode := Allocation.place numberSlots BoundedIndex.program
def debit : Block 24 := seq (assign 11 16) (Allocation.place debitSlots TargetDebit.program)
def guardIndex (ok : Bool) : Block 24 := if ok then skip else clear 16
def check := WordArithmetic.select (13 : Fin 24) guardIndex
def program : Block 24 := seq takeDigit (seq decode (seq debit check))

def pay (xs : List ℕ) : ℕ→List ℕ×Bool | 0=>(xs,true) | n+1=>TargetDebit.lower xs n

def termIndex (xs : List ℕ) (n : ℕ) := if (pay xs n).2 then n else 0

theorem stable : Stable program := by
  have good (b : Bool) : Stable (guardIndex b) := by cases b <;> first | exact clear_stable _ | exact stable_skip
  exact growth_seq (Allocation.growth chunkSlots WordChunk.stable)
    (growth_seq (Allocation.growth numberSlots BoundedIndex.stable) (growth_seq
      (growth_seq (assign_stable 11 16) (Allocation.growth debitSlots TargetDebit.stable))
      (WordArithmetic.selectGrowth 13 guardIndex good)))

theorem polynomial : Poly program := poly_seq (Allocation.polynomial _ WordChunk.polynomial)
  (poly_seq (Allocation.polynomial _ BoundedIndex.polynomial) (poly_seq
    (poly_seq (assign_poly _ _) (Allocation.polynomial _ TargetDebit.polynomial))
    (WordArithmetic.selectPoly _ _ (fun ok=>by cases ok <;> first | exact clear_poly _ | exact poly_skip))))

theorem checked (s : Store 24) (ok : Bool) (flag : s 13=[ok]) :
    let t := check.proc.result s
    t 0=s 0 ∧ t 2=s 2 ∧ t 13=s 13 ∧ t 16=(if ok then s 16 else []) := by
  have h := WordArithmetic.selectRun (13:Fin 24) guardIndex s ok [] flag
  change check.proc.result s=(guardIndex ok).proc.result s at h
  dsimp only; rw [h]; cases ok <;> simp (disch := decide) [guardIndex,skip,clear,Function.update_of_ne]

private theorem readField (s : Store 24) (bits tail : List Bool) (raw : s 0=bits++tail) (width : (s 1).length=bits.length) :
    let a := takeDigit.proc.result s
    a 0=tail ∧ a 5=bits ∧ a 2=s 2 ∧ a 4=s 4 := by
  have inside (j : Fin 5) : takeDigit.proc.result s (chunkSlots j)=WordChunk.program.proc.result (s ∘ chunkSlots) j := Allocation.atPort _ _ _ _
  obtain ⟨digit,rest,_⟩ := WordChunk.run (s ∘ chunkSlots)
  have h := (inside 0).trans rest
  have x := (inside 2).trans digit
  change takeDigit.proc.result s 0=(s 0).drop (s 1).length at h
  change takeDigit.proc.result s 5=WordChunk.padded (s 1).length (s 0) at x
  rw [width,raw,List.drop_append_length] at h
  rw [width,raw,WordChunk.readPrefix] at x
  exact ⟨h,x,Allocation.away chunkSlots s (WordChunk.program.proc.result (s ∘ chunkSlots)) 2 (by decide),Allocation.away chunkSlots s (WordChunk.program.proc.result (s ∘ chunkSlots)) 4 (by decide)⟩

private theorem number (s : Store 24) :
    let t := decode.proc.result s
    t 16=List.replicate (min (s 4).length (bitsValue (s 5))) true ∧ t 0=s 0 ∧ t 2=s 2 := by
  exact ⟨(Allocation.atPort numberSlots s (BoundedIndex.program.proc.result (s ∘ numberSlots)) 2).trans
    (BoundedIndex.run (s ∘ numberSlots)),Allocation.away numberSlots s (BoundedIndex.program.proc.result (s ∘ numberSlots)) 0 (by decide),Allocation.away numberSlots s (BoundedIndex.program.proc.result (s ∘ numberSlots)) 2 (by decide)⟩

private theorem scanPayment (xs : List ℕ) (n : ℕ) :
    let out := TargetDebit.scan (TargetDebit.encoding xs) (TargetDebit.start n)
    out.1=TargetDebit.encoding (pay xs n).1 ∧ out.2.good=(pay xs n).2 := by
  cases n with
  | zero => simp [TargetDebit.start,TargetDebit.doneScan,TargetDebit.Cursor.good,pay]
  | succ j => exact TargetDebit.counted xs j

private theorem debitResult (s : Store 24) (xs : List ℕ) (n : ℕ) (raw : s 2=TargetDebit.encoding xs)
    (idx : s 16=List.replicate n true) :
    let d := debit.proc.result s
    d 0=s 0 ∧ d 2=TargetDebit.encoding (pay xs n).1 ∧ d 13=[(pay xs n).2] ∧ d 16=s 16 := by
  let c := (assign (11:Fin 24) 16).proc.result s
  have c11 : c 11=List.replicate n true := by simpa only [c,assign,Proc.assign_result,Function.update_self] using idx
  have c2 : c 2=TargetDebit.encoding xs := ((assign (11:Fin 24) 16).frame 2 (by decide) s).trans raw
  have h := TargetDebit.run (c ∘ debitSlots)
  have port (j : Fin 6) : debit.proc.result s (debitSlots j)=TargetDebit.program.proc.result (c ∘ debitSlots) j :=
    Allocation.atPort debitSlots c _ j
  have payWord := (port 0).trans h.1
  have flagWord := (port 3).trans h.2.1
  change debit.proc.result s 2=(TargetDebit.scan (c 2) (TargetDebit.start (c 11).length)).1 at payWord
  change debit.proc.result s 13=[(TargetDebit.scan (c 2) (TargetDebit.start (c 11).length)).2.good] at flagWord
  rw [c2,c11,List.length_replicate] at payWord flagWord
  obtain ⟨cell,flag⟩ := scanPayment xs n
  exact ⟨(Allocation.away debitSlots c (TargetDebit.program.proc.result (c ∘ debitSlots)) 0 (by decide)).trans ((assign (11:Fin 24) 16).frame 0 (by decide) s),
    payWord.trans cell,flagWord.trans (congrArg (fun b=>[b]) flag),
    (Allocation.away debitSlots c (TargetDebit.program.proc.result (c ∘ debitSlots)) 16 (by decide)).trans ((assign (11:Fin 24) 16).frame 16 (by decide) s)⟩

private theorem adjust (xs : List ℕ) (n : ℕ) :
    (if (pay xs n).2 then List.replicate n true else [])=List.replicate (termIndex xs n) true := by
  cases h : (pay xs n).2 <;> simp [termIndex,h]

attribute [local irreducible] takeDigit decode debit check

theorem effect (s : Store 24) (bits tail : List Bool) (xs : List ℕ) (cap : ℕ)
    (input : s 0=bits++tail) (width : (s 1).length=bits.length) (limit : (s 4).length=cap)
    (target : s 2=TargetDebit.encoding xs) :
    let n := min cap (bitsValue bits)
    let t := program.proc.result s
    t 0=tail ∧ t 2=TargetDebit.encoding (pay xs n).1 ∧ t 13=[(pay xs n).2] ∧ t 16=List.replicate (termIndex xs n) true := by
  let n := min cap (bitsValue bits)
  let a := takeDigit.proc.result s
  let b := decode.proc.result a
  let d := debit.proc.result b
  obtain ⟨rest,field,kept,cap_⟩ := readField s bits tail input width
  obtain ⟨number_,same0,same2⟩ := number a
  change b 16=List.replicate (min (a 4).length (bitsValue (a 5))) true at number_
  have old4 : a 4=s 4 := cap_
  have source : a 5=bits := field
  rw [old4,limit,source] at number_
  obtain ⟨d0,cell,flag,d16⟩ := debitResult b xs n (same2.trans (kept.trans target)) number_
  obtain ⟨g0,g2,g13,g16⟩ := checked d (pay xs n).2 flag
  have side : d 16=List.replicate n true := d16.trans number_
  have select_ : (if (pay xs n).2 then d 16 else [])=List.replicate (termIndex xs n) true := by rw [side]; exact adjust _ _
  exact ⟨g0.trans (d0.trans (same0.trans rest)),g2.trans cell,g13.trans flag,g16.trans select_⟩

end Ssc.WordCode.PacketDigit


