-- Prove2me | Definitions.hex_8f.hex_5b.Def_SscOriginalPorts
-- name    : SscOriginalPorts
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:14.562233+00:00
-- url     : https://prove2.me/theorems/8f5bd40d-da13-5b42-a5fe-6650114b15e2
-- title:
--   Original port lists
-- statement:
--   A polynomial-time finite program translates an original vertex's ordered edge indices into a recursive port record.

import Definitions.hex_d8.hex_70.Def_SscExternalFields
import Definitions.hex_0b.hex_23.Def_SscWordLimit
import Definitions.hex_10.hex_15.Def_SscWordProcedureInit
import Definitions.hex_b9.hex_2b.Def_SscVertexRecords

namespace Ssc.D1.OriginalPorts

open WordCode WordCode.WordProcedure WordCode.Resources

def external (ns : List ℕ) (tail : List Bool) := ns.foldr UnaryReader.encoded tail
def packed (ns : List ℕ) := ns.flatMap TapeCodec.natural.write

theorem fieldLength (n : ℕ) (tail : List Bool) : (UnaryReader.encoded n tail).length=2*(n+1)+tail.length := by
  induction n with
  | zero => simp [UnaryReader.zero_encoded]; omega
  | succ n ih => rw [UnaryReader.succ_encoded,List.length_cons,List.length_cons,ih]; omega

theorem available (ns : List ℕ) (tail : List Bool) : ns.length≤(external ns tail).length := by
  induction ns with
  | nil => simp [external]
  | cons n ns ih =>
    change ns.length+1≤(UnaryReader.encoded n (external ns tail)).length
    rw [fieldLength]; omega

def readN := ExternalFields.valueOp.place (Fin.castAddEmb 6)
def skipN := ExternalFields.restOp.place (Fin.castAddEmb 6)

def step : WordProcedure.Command 6 9 := sequence [
  call readN 4 ![0],appendTo 3 4,appendTo 3 5,call skipN 0 ![0]]

private theorem after (s : Store 6) :
    step.eval s=Function.update (Function.update (Function.update s 4 (ExternalFields.number (s 0))) 3
      (s 3++ExternalFields.number (s 0)++s 5)) 0 (ExternalFields.rest (s 0)) := by
  simp (disch := decide) [step,readN,skipN,ExternalFields.valueOp,ExternalFields.restOp,Operation.place,Function.update_of_ne]

private theorem unchanged (s : Store 6) (j : Fin 6) (a : j≠0) (b : j≠3) (c : j≠4) : step.eval s j=s j := by
  rw [after]; simp only [Function.update_of_ne a,Function.update_of_ne b,Function.update_of_ne c]

def consume := WordLimit.loop (by decide : 9≤9) 2 1 step
  (fun s=>unchanged s 1 (by decide) (by decide) (by decide))
  (fun s=>unchanged s 2 (by decide) (by decide) (by decide))

def setup : WordProcedure.Command 6 9 := sequence [
  copyTo 2 0,call readN 1 ![0],call skipN 0 ![0],copyTo 3 1,bitAt 5 false,appendTo 3 5,clearAt 4]

def program := setup.thenDo consume

private theorem walk (ns : List ℕ) (tail : List Bool) (s : Store 6)
    (ct : (s 1).length=ns.length) (inp : s 0=external ns tail) (mark : s 5=[false])
    (room : (s 3).length+(external ns tail).length≤(s 2).length) :
    let out := iterate 1 (WordLimit.clipped (by decide : 9≤9) 2 1 step).eval (s 1) s
    out 0=tail ∧ out 3=s 3++packed ns := by
  induction ns generalizing s with
  | nil =>
    have empty : s 1=[] := List.length_eq_zero_iff.mp ct
    dsimp only
    rw [empty]; simpa [packed,iterate] using (show s 0=tail ∧ s 3=s 3 from ⟨inp,rfl⟩)
  | cons n ns ih =>
    cases count : s 1 with
    | nil => simp [count] at ct
    | cons b bs =>
      let rem_ := external ns tail
      let a := Function.update s (1:Fin 6) bs
      let t := step.eval a
      have ax : a 0=UnaryReader.encoded n rem_ := (Function.update_of_ne (by decide) ..).trans inp
      have plen := fieldLength n rem_
      change (s 3).length+(UnaryReader.encoded n rem_).length≤(s 2).length at room
      obtain ⟨number,suffix⟩ := ExternalFields.split n rem_
      have val : ExternalFields.number (a 0)=List.replicate n true := ax ▸ number
      have next : t 0=rem_ := by simp [t,after,ax,suffix]
      have keep (j : Fin 6) (h0 : j≠0) (h1 : j≠1) (h3 : j≠3) (h4 : j≠4) : t j=s j :=
        (unchanged a j h0 h3 h4).trans (Function.update_of_ne h1 ..)
      have cap : t 2=s 2 := keep 2 (by decide) (by decide) (by decide) (by decide)
      have gate : t 5=[false] := (keep 5 (by decide) (by decide) (by decide) (by decide)).trans mark
      have remaining : t 1=bs := (unchanged a 1 (by decide) (by decide) (by decide)).trans (Function.update_self ..)
      have number_ : t 4=List.replicate n true := by
        simpa (disch := decide) only [t,after,Function.update_of_ne,Function.update_self] using val
      have out : t 3=s 3++TapeCodec.natural.write n := by
        simp (disch := decide) [t,after,ax,a,inp,mark,ExternalFields.split,TapeCodec.natural,List.append_assoc,Function.update_of_ne,external,rem_]
      have left : bs.length=ns.length := by simpa [count] using ct
      have size : (t 3).length=(s 3).length+n+1 := by rw [out,List.length_append,TapeCodec.natural_size]; omega
      have limit : (t 3).length+rem_.length≤(s 2).length := by omega
      have fit : Fits t (t 2).length := by
        intro j; rw [cap]; fin_cases j
        · change (t 0).length≤(s 2).length; rw [next]; omega
        · change (t 1).length≤(s 2).length; rw [remaining,left]; have := available ns tail; change ns.length≤rem_.length at this; omega
        · change (t 2).length≤(s 2).length; rw [cap]
        · change (t 3).length≤(s 2).length; omega
        · change (t 4).length≤(s 2).length; rw [number_,List.length_replicate]; omega
        · change (t 5).length≤(s 2).length; rw [gate]; change 1≤_; omega
      have cut := WordLimit.within (by decide : 9≤9) 2 1 step a fit
      dsimp only
      simp only [iterate]
      change iterate 1 _ bs ((WordLimit.clipped (by decide : 9≤9) 2 1 step).eval a) 0=tail ∧ iterate 1 _ bs ((WordLimit.clipped (by decide : 9≤9) 2 1 step).eval a) 3=_
      rw [cut]
      have body := ih t (remaining ▸ left) next gate (cap ▸ limit)
      rw [remaining] at body
      refine ⟨body.1,?_⟩
      change iterate 1 _ bs t 3=_
      rw [body.2,out]
      simp [packed,List.append_assoc]

theorem run (ns : List ℕ) (tail : List Bool) (s : Store 6)
    (raw : s 0=UnaryReader.encoded ns.length (external ns tail)) :
    let t := program.eval s
    t 0=tail ∧ t 3=TapeCodec.natural.write ns.length++packed ns := by
  let a := setup.eval s
  obtain ⟨head_,tail_⟩ := ExternalFields.split ns.length (external ns tail)
  have f : a 0=external ns tail ∧ a 1=List.replicate ns.length true ∧ a 2=s 0 ∧
      a 3=TapeCodec.natural.write ns.length ∧ a 5=[false] := by
    simp (disch := decide) [a,setup,readN,skipN,Operation.place,ExternalFields.valueOp,ExternalFields.restOp,
      Function.update_of_ne,raw,head_,tail_,TapeCodec.natural]
  have room : (a 3).length+(external ns tail).length≤(a 2).length := by
    rw [f.2.2.2.1,f.2.2.1,raw,TapeCodec.natural_size,fieldLength]; omega
  have h := walk ns tail a (by rw [f.2.1,List.length_replicate]) f.1 f.2.2.2.2 room
  exact ⟨h.1,h.2.trans (congrArg (·++packed ns) f.2.2.2.1)⟩

def data := exportWord (n:=1) (t:=5) program 3
def remainder := exportWord (n:=1) (t:=5) program 0

end Ssc.D1.OriginalPorts


