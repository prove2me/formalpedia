-- Prove2me | Definitions.hex_cd.hex_64.Def_SscPortGather
-- name    : SscPortGather
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:19.866533+00:00
-- url     : https://prove2.me/theorems/cd6415fa-3a1c-5e59-be81-5fbab77562a5
-- title:
--   Reading the incident bits of a stored vertex
-- statement:
--   The streaming register routine reads an arity and its incident-edge indices and selects the corresponding bits of the current assignment.

import Definitions.hex_60.hex_fc.Def_SscPackedNat
import Definitions.hex_d8.hex_67.Def_SscWordAllocation
import Definitions.hex_81.hex_2f.Def_SscWordArithmeticBounds
import Definitions.hex_bd.hex_9f.Def_SscWireReader
import Definitions.hex_cb.hex_4c.Def_SscPacketCodec

namespace Ssc.D1.PortGather

open WordCode WordCode.Block WordCode.Resources

def headerSlots : Fin 3 ↪ Fin 8 := ⟨![0,4,3],by decide⟩
def indexSlots : Fin 3 ↪ Fin 8 := ⟨![0,5,3],by decide⟩

def field (e : Fin 3 ↪ Fin 8) := Allocation.place e PackedNat.program
def skipBits : Block 8 := times 5 (Block.tail 6)
def prepare : Block 8 := series [field indexSlots,assign 6 1,skipBits]
def emitBit : Block 8 := WordArithmetic.select 6 (push 7)
def body : Block 8 := seq prepare emitBit
def loop : Block 8 := times 4 body
def start : Block 8 := seq (clear 7) (field headerSlots)
def finish : Block 8 := seq (clear 2) (moveRev 7 2)
def program : Block 8 := seq start (seq loop finish)

theorem readField (e : Fin 3 ↪ Fin 8) (s : Store 8) :
    let t := (field e).proc.result s
    let p := PackedNat.split (s (e 0))
    t (e 0)=p.2 ∧ t (e 1)=List.replicate p.1 true ∧ t (e 2)=[] := by
  dsimp only
  have at_ (j : Fin 3) : (field e).proc.result s (e j)=PackedNat.program.proc.result (s ∘ e) j :=
    Allocation.atPort e s _ j
  rw [at_,at_,at_]; exact PackedNat.run _

private theorem skipRun (s : Store 8) :
    skipBits.proc.result s 6=(s 6).drop (s 5).length ∧ skipBits.proc.result s 5=[] := by
  have h := VertexProof.countedShift (5:Fin 8) 6 (by decide) (Block.tail 6) (by decide) 1 2
    (fun a=>by simp [Block.tail,List.drop_one]) (fun _=>rfl) s
  exact ⟨by simpa [skipBits] using h.1,h.2.1⟩

private theorem headRun (s : Store 8) :
    emitBit.proc.result s=Function.update s 7 ((s 6).headD false::s 7) := by
  cases h : s 6 with
  | nil => simp [emitBit,WordArithmetic.select,branch,Proc.choose,push,h]
  | cons x xs => cases x <;> simp [emitBit,WordArithmetic.select,branch,Proc.choose,push,h]

def lookup (word : List Bool) (i : ℕ) : Bool := word[i]?.getD false

theorem bodyRun (s : Store 8) :
    let p := PackedNat.split (s 0)
    let t := body.proc.result s
    t 0=p.2 ∧ t 1=s 1 ∧ t 4=s 4 ∧ t 7=lookup (s 1) p.1::s 7 := by
  let a := (field indexSlots).proc.result s
  let b := (assign (6:Fin 8) 1).proc.result a
  let c := skipBits.proc.result b
  have ⟨ai,an,_⟩ := readField indexSlots s
  change a 0=(PackedNat.split (s 0)).2 at ai
  change a 5=List.replicate (PackedNat.split (s 0)).1 true at an
  have aw : a 1=s 1 := (field indexSlots).frame 1 (by decide) s
  have ar : a 7=s 7 := (field indexSlots).frame 7 (by decide) s
  have ac : a 4=s 4 := (field indexSlots).frame 4 (by decide) s
  have bw : b 6=s 1 := by simp [b,assign,aw]
  have bn : b 5=List.replicate (PackedNat.split (s 0)).1 true := by simpa (disch := decide) [b,assign,Function.update_of_ne] using an
  have bit : (c 6).headD false=lookup (s 1) (PackedNat.split (s 0)).1 := by
    change (skipBits.proc.result b 6).headD false=_
    rw [(skipRun b).1,bn,bw,List.length_replicate]
    simp [List.headD_eq_head?_getD,List.head?_drop,lookup]
  have same (j : Fin 8) (a5 : j≠5) (a6 : j≠6) : c j=a j := by
    rw [show c j=b j from skipBits.frame j (by simp [skipBits,times,Block.tail,a5,a6]) b]
    simp [b,assign,Function.update_of_ne a6]
  change emitBit.proc.result c 0=_ ∧ emitBit.proc.result c 1=_ ∧ emitBit.proc.result c 4=_ ∧ emitBit.proc.result c 7=_
  have bit' : (c 6).head?.getD false=lookup (s 1) (PackedNat.split (s 0)).1 := by simpa using bit
  simp (disch := decide) [headRun,bit',same,ai,aw,ar,ac,Function.update_of_ne]

def collect (bits : List Bool) : ℕ→List Bool→List Bool × List Bool
  | 0,src => ([],src)
  | n+1,src =>
    let p := PackedNat.split src
    let more := collect bits n p.2
    (lookup bits p.1::more.1,more.2)

private theorem many (n : ℕ) (s : Store 8) (count : (s 4).length=n) :
    let p := collect (s 1) n (s 0)
    let t := loop.proc.result s
    t 0=p.2 ∧ t 7=p.1.reverse++s 7 := by
  dsimp only
  have safe : (4:Fin 8)∉body.writes := by decide
  induction n generalizing s with
  | zero =>
    have emp := List.length_eq_zero_iff.mp count
    have h := (Proc.repeat_empty 4 body.proc (body.frame 4 safe) s emp).1
    change loop.proc.result s=s at h
    simp [h,collect]
  | succ n ih =>
    cases flag : s 4 with
    | nil => simp [flag] at count
    | cons b bs =>
      let a := Function.update s (4:Fin 8) bs
      let t := body.proc.result a
      have h := (Proc.repeat_step 4 body.proc (body.frame 4 safe) s b bs flag).1
      change loop.proc.result s=loop.proc.result t at h
      obtain ⟨raw,w,len,acc⟩ := bodyRun a
      have nt : (t 4).length=n := by
        rw [show t 4=bs from len.trans (Function.update_self ..)]; simpa [flag] using count
      have tw : t 1=s 1 := w.trans (by simp (disch := decide) [a,Function.update_of_ne])
      have tr : t 0=(PackedNat.split (s 0)).2 := by simpa (disch := decide) [a,Function.update_of_ne] using raw
      have ta : t 7=lookup (s 1) (PackedNat.split (s 0)).1::s 7 := by simpa (disch := decide) [a,Function.update_of_ne] using acc
      obtain ⟨z,r⟩ := ih t nt
      rw [h]
      exact ⟨by simpa [collect,tw,tr] using z,by simpa [collect,tw,tr,ta,List.append_assoc] using r⟩

theorem collectValid (bits : List Bool) (ports : List ℕ) (tail : List Bool) :
    collect bits ports.length (ports.flatMap TapeCodec.natural.write++tail)=(ports.map (lookup bits),tail) := by
  induction ports with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.length_cons,List.flatMap_cons,List.append_assoc,collect,List.map_cons]
    rw [show PackedNat.split (TapeCodec.natural.write a++(xs.flatMap TapeCodec.natural.write++tail))=
        (a,xs.flatMap TapeCodec.natural.write++tail) by
      simpa [TapeCodec.natural,List.append_assoc] using PackedNat.splitCode a (xs.flatMap TapeCodec.natural.write++tail)]
    simp [ih]

/-- The first word is the arity followed by the incident edge numbers. The returned
assignment bits occur in that port order; the following vertex record stays available. -/
theorem run (s : Store 8) (ports : List ℕ) (payload : List Bool)
    (raw : s 0=TapeCodec.natural.write ports.length++(ports.flatMap TapeCodec.natural.write++payload)) :
    program.proc.result s 0=payload ∧ program.proc.result s 2=ports.map (lookup (s 1)) := by
  let a := (clear (7:Fin 8)).proc.result s
  let b := (field headerSlots).proc.result a
  let t := loop.proc.result b
  have hb := readField headerSlots a
  have exp : PackedNat.split (a 0)=(ports.length,ports.flatMap TapeCodec.natural.write++payload) := by
    simpa (disch := decide) [a,clear,raw,TapeCodec.natural,List.append_assoc,Function.update_of_ne] using
      PackedNat.splitCode ports.length (ports.flatMap TapeCodec.natural.write++payload)
  have src : b 0=ports.flatMap TapeCodec.natural.write++payload := hb.1.trans (congrArg Prod.snd exp)
  have cnt : (b 4).length=ports.length := by
    have h : b 4=List.replicate (PackedNat.split (a 0)).1 true := hb.2.1
    simp [h,exp]
  have bits : b 1=s 1 := ((field headerSlots).frame 1 (by decide) a).trans (by simp (disch := decide) [a,clear,Function.update_of_ne])
  have acc : b 7=[] := ((field headerSlots).frame 7 (by decide) a).trans (by simp [a,clear])
  have ⟨r,o⟩ := many ports.length b cnt
  rw [src,bits,collectValid] at r o
  change finish.proc.result t 0=payload ∧ finish.proc.result t 2=_
  exact ⟨(finish.frame 0 (by decide) t).trans r,by simp (disch := decide) [finish,seq,moveRev,transfer,clear,Function.update_of_ne,t,o,acc]⟩

end Ssc.D1.PortGather


