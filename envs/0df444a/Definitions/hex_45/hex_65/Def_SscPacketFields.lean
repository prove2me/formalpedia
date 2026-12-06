-- Prove2me | Definitions.hex_45.hex_65.Def_SscPacketFields
-- name    : SscPacketFields
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:07:25.983476+00:00
-- url     : https://prove2.me/theorems/4565d83a-ba03-50e4-9b32-8b54071ce6b9
-- title:
--   Decode packet fields
-- statement:
--   Parse the targets and row count, compute the mode width, and initialize the counter word.

import Definitions.hex_f5.hex_e2.Def_SscTargetPrefix
import Definitions.hex_e4.hex_b7.Def_SscModeWidth
import Definitions.hex_e8.hex_ee.Def_SscPacketTerm

namespace Ssc.D1.PacketFields

open WordCode WordCode.Block WordCode.Resources

def prefixSlots : Fin 10 ↪ Fin 24 := Fin.castAddEmb 14
def countSlots : Fin 3 ↪ Fin 24 := ⟨![0,17,22],by decide⟩
def widthSlots : Fin 4 ↪ Fin 24 := ⟨![5,6,7,1],by decide⟩
def wordSlots : Fin 5 ↪ Fin 24 := ⟨![10,11,19,12,13],by decide⟩

def header : Block 24 := seq (assign 23 1) (seq (Allocation.place prefixSlots TargetPrefix.program) (Allocation.place countSlots PackedNat.program))
def width : Block 24 := seq (assign 5 23) (Allocation.place widthSlots ModeWidth.program)
def counter : Block 24 := seq (assign 10 1) (seq (assign 11 17) (Allocation.place wordSlots BinaryWord.broadcast.code))
def cap : Block 24 := seq (assign 4 23) (push 4 true)
def program : Block 24 := seq header (seq width (seq counter cap))

theorem polynomial : Poly program := poly_seq (poly_seq (assign_poly _ _) (poly_seq (Allocation.polynomial _ TargetPrefix.polynomial)
    (Allocation.polynomial _ PackedNat.polynomial))) (poly_seq (poly_seq (assign_poly _ _) (Allocation.polynomial _ ModeWidth.polynomial))
    (poly_seq (poly_seq (assign_poly _ _) (poly_seq (assign_poly _ _) (Allocation.polynomial _ BinaryWord.broadcast.polynomial)))
      (poly_seq (assign_poly _ _) (push_poly _ _))))

theorem copied {N} (a b : Fin N) (s : Store N) : (assign a b).proc.result s a=s b := PacketTerm.copyValue a b s

theorem headerRun (s : Store 24) (xs : List ℕ) (r : ℕ) (tail : List Bool)
    (input : s 0=TargetDebit.encoding xs++(TapeCodec.natural.write r++tail)) (size : (s 1).length=xs.length) :
    let t := header.proc.result s
    t 0=tail ∧ t 2=TargetDebit.encoding xs ∧ t 17=List.replicate r true ∧ t 23=s 1 := by
  let a := (assign (23:Fin 24) 1).proc.result s
  let b := (Allocation.place prefixSlots TargetPrefix.program).proc.result a
  have raw : (a ∘ prefixSlots) 0=TargetDebit.encoding xs++(TapeCodec.natural.write r++tail) :=
    ((assign (23:Fin 24) 1).frame 0 (by decide) s).trans input
  have count : ((a ∘ prefixSlots) 1).length=xs.length := (congrArg List.length ((assign (23:Fin 24) 1).frame 1 (by decide) s)).trans size
  have p := TargetPrefix.run xs _ (a ∘ prefixSlots) raw count
  have at_ (j : Fin 10) : b (prefixSlots j)=TargetPrefix.program.proc.result (a ∘ prefixSlots) j := Allocation.atPort prefixSlots a _ j
  have word : b 0=TapeCodec.natural.write r++tail := (at_ 0).trans p.1
  have data : b 2=TargetDebit.encoding xs := (at_ 2).trans p.2
  have skip : b 23=s 1 := (Allocation.away prefixSlots a (TargetPrefix.program.proc.result (a ∘ prefixSlots)) 23 (by decide)).trans (copied _ _ s)
  have h := PackedNat.run (b ∘ countSlots)
  have part (j : Fin 3) : header.proc.result s (countSlots j)=PackedNat.program.proc.result (b ∘ countSlots) j :=
    Allocation.atPort countSlots b _ j
  have raw_ := (part 0).trans h.1
  have val := (part 1).trans h.2.1
  change header.proc.result s 0=(PackedNat.split (b 0)).2 at raw_
  change header.proc.result s 17=List.replicate (PackedNat.split (b 0)).1 true at val
  have parsed : PackedNat.split (b 0)=(r,tail) := by simp [word,TapeCodec.natural,List.append_assoc,PackedNat.splitCode]
  rw [parsed] at raw_ val
  have away (j : Fin 24) (ne : ¬∃i,countSlots i=j) : header.proc.result s j=b j :=
    Allocation.away countSlots b (PackedNat.program.proc.result (b ∘ countSlots)) j ne
  exact ⟨raw_,(away 2 (by decide)).trans data,val,(away 23 (by decide)).trans skip⟩

theorem widthRun (s : Store 24) : width.proc.result s 1=List.replicate (Nat.clog 2 ((s 23).length+1)) false := by
  let a := (assign (5:Fin 24) 23).proc.result s
  have w := (Allocation.atPort widthSlots a (ModeWidth.program.proc.result (a ∘ widthSlots)) 3).trans
    (ModeWidth.run (a ∘ widthSlots)).2.2.2
  change width.proc.result s 1=List.replicate (Nat.clog 2 ((a 5).length+1)) false at w
  simpa only [show a 5=s 23 from copied 5 23 s] using w

theorem copyZeros (w r : ℕ) : BinaryWord.copies (List.replicate w false) r=List.replicate (r*w) false := by
  induction r with
  | zero => simp [BinaryWord.copies]
  | succ r ih => rw [BinaryWord.copies_succ,ih,Nat.succ_mul,Nat.add_comm,List.replicate_add]

theorem counterRun (s : Store 24) (r w : ℕ) (first : s 1=List.replicate w false) (how : (s 17).length=r) :
    counter.proc.result s 19=List.replicate (r*w) false := by
  let a := (assign (10:Fin 24) 1).proc.result s
  let b := (assign (11:Fin 24) 17).proc.result a
  have left : b 10=List.replicate w false := ((assign (11:Fin 24) 17).frame 10 (by decide) a).trans ((copied _ _ s).trans first)
  have right : (b 11).length=r := (congrArg List.length ((copied 11 17 a).trans ((assign (10:Fin 24) 1).frame 17 (by decide) s))).trans how
  have h := (Allocation.atPort wordSlots b (BinaryWord.broadcast.code.proc.result (b ∘ wordSlots)) 2).trans (BinaryWord.broadcast.correct (b ∘ wordSlots))
  change counter.proc.result s 19=BinaryWord.copies (b 10) (b 11).length at h
  rw [h,left,right,copyZeros]

attribute [local irreducible] header

theorem run (s : Store 24) (xs : List ℕ) (r : ℕ) (tail : List Bool)
    (input : s 0=TargetDebit.encoding xs++(TapeCodec.natural.write r++tail)) (size : (s 1).length=xs.length) :
    let w := Nat.clog 2 (xs.length+1)
    let t := program.proc.result s
    t 0=tail ∧ t 2=TargetDebit.encoding xs ∧ t 17=List.replicate r true ∧ t 1=List.replicate w false ∧
    t 19=List.replicate (r*w) false ∧ (t 4).length=xs.length+1 := by
  let a := header.proc.result s
  let b := width.proc.result a
  let c := counter.proc.result b
  let w := Nat.clog 2 (xs.length+1)
  obtain ⟨src,data,rows,modes⟩ := headerRun s xs r tail input size
  have h : b 1=List.replicate w false := by
    have h := widthRun a; change b 1=List.replicate (Nat.clog 2 ((a 23).length+1)) false at h
    rw [show a 23=s 1 from modes,size] at h; exact h
  have saved (j : Fin 24) (ne : j∉width.writes) : b j=a j := width.frame j ne a
  have count : b 17=List.replicate r true := (saved 17 (by decide)).trans rows
  have zeros : c 19=List.replicate (r*w) false := counterRun b r w h (by rw [count,List.length_replicate])
  have later (j : Fin 24) (ne : j∉counter.writes) : c j=b j := counter.frame j ne b
  have last (j : Fin 24) (ne : j≠4) : cap.proc.result c j=c j := cap.frame j (by simp [cap,seq,assign,push,ne]) c
  have cap_ : cap.proc.result c 4=true::c 23 := by simp [cap,seq,assign,push]
  have retain (j : Fin 24) (h : j≠4) (g : j∉counter.writes) (f : j∉width.writes) :
      cap.proc.result c j=a j := (last j h).trans ((later j g).trans (saved j f))
  have finalWidth : (cap.proc.result c 4).length=xs.length+1 := by
    rw [cap_,show c 23=s 1 from (later 23 (by decide)).trans ((saved 23 (by decide)).trans modes),List.length_cons,size]
  exact ⟨(retain 0 (by decide) (by decide) (by decide)).trans src,(retain 2 (by decide) (by decide) (by decide)).trans data,
    (retain 17 (by decide) (by decide) (by decide)).trans rows,(last 1 (by decide)).trans ((later 1 (by decide)).trans h),
    (last 19 (by decide)).trans zeros,finalWidth⟩

end Ssc.D1.PacketFields


