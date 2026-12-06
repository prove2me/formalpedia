-- Prove2me | Definitions.hex_13.hex_59.Def_SscSourceRun
-- name    : SscSourceRun
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:07:08.508841+00:00
-- url     : https://prove2.me/theorems/13594405-9ee9-5ce6-9e1d-4c554c51a8ec
-- title:
--   Correctness of source evaluation
-- statement:
--   The counted product consumes its complete source list.

import Definitions.hex_06.hex_f0.Def_SscSourceMachine

namespace Ssc.D1.SourceMachine

open WordCode WordCode.Block WordCode.Resources WordRing WordPlan CoefficientProgram

private structure Running {v A} (K : Kernel v) (params : Store v) (enc : A→List Bool) (x : A) (s : Store (v+32)) (acc : A) : Prop where
  cfg : Agrees K.settings (s ∘ internal v) params
  multiplier : s (publicPort v 4)=enc x
  value : s (publicPort v 20)=enc acc

private theorem one {v A} (K : Kernel v) (params : Store v) (ops : RingCode A) (enc : A→List Bool)
    (valid : Implements K params ops enc) (x : A) (s : Store (v+32)) (acc : A) (b : Bool) (rest : List Bool)
    (_guard : s (publicPort v 9)=b::rest) (h : Running K params enc x s acc) :
    Running K params enc x ((call K mulCmd).proc.result (Function.update s (publicPort v 9) rest)) (ops.mul acc x) := by
  let a := Function.update s (publicPort v 9) rest
  have same (j : Reg) (ne : j≠9) : a (publicPort v j)=s (publicPort v j) := Function.update_of_ne ((publicPort v).injective.ne ne) .. 
  have cfg : Agrees K.settings (a ∘ internal v) params := fun j hj=>(Function.update_of_ne (ip j 9) _ _).trans (h.cfg j hj)
  have left := (same 20 (by decide)).trans h.value
  have right := (same 4 (by decide)).trans h.multiplier
  have r := runOne K params ops enc valid (s:=a) (x:=a ∘ publicPort v) ⟨fun _=>rfl,cfg⟩
    (One.ring acc x .mul 20 20 4 left right)
  exact ⟨r.settings,((call K mulCmd).frame _ (by rw [callWrites]; decide) a).trans right,
    (r.visible 20).trans (Function.update_self ..)⟩

def product {A} (ops : RingCode A) (x : A) (bs : List Bool) (a : A) := bs.foldl (fun acc _=>ops.mul acc x) a

theorem productRead {A R} [CommRing R] (ops : RingCode A) (read : A→R) (ok : ops.Correct read)
    (x : A) (bs : List Bool) (a : A) : read (product ops x bs a)=read a*(read x)^bs.length := by
  induction bs generalizing a with
  | nil => simp [product]
  | cons b bs ih =>
    change read (product ops x bs (ops.mul a x))=_
    rw [ih,ok.2.2.2,List.length_cons,pow_succ]; ring

theorem multiply {v w A} (K : Kernel v) (params : Store v) (ops : RingCode A) (codec : TapeCodec A)
    (valid : Implements K params ops codec.write) (bits : List Bool) (s : Store (v+32)) (acc x : A)
    (f : Frame (w:=w) K params ops codec bits s) (data : s (publicPort v 4)=codec.write x) (prev : s (publicPort v 20)=codec.write acc) :
    let t := (power K).proc.result s
    Frame (w:=w) K params ops codec bits t ∧ t (publicPort v 0)=s (publicPort v 0) ∧
      t (publicPort v 20)=codec.write (product ops x (s (publicPort v 9)) acc) := by
  have safe : publicPort v 9∉(call K mulCmd).writes := by rw [callWrites]; decide
  have initial : Running K params codec.write x s acc := ⟨f.env,data,prev⟩
  have end_ := countedInvariant (publicPort v 9) (call K mulCmd) safe (Running K params codec.write x)
    (fun a _=>ops.mul a x) (one K params ops codec.write valid x) s acc initial
  have keep (j : Reg) (h : j≠9) (z : j≠20) : (power K).proc.result s (publicPort v j)=s (publicPort v j) :=
    (power K).frame _ (by simp [power,times,callWrites,mulCmd,dest,h,z]) s
  exact ⟨⟨end_.cfg,(keep 1 (by decide) (by decide)).trans f.args,(congrArg List.length (keep 2 (by decide) (by decide))).trans f.width,
    (keep 3 (by decide) (by decide)).trans f.zero⟩,keep 0 (by decide) (by decide),end_.value⟩

theorem single {v w A R} [CommRing R] (K : Kernel v) (params : Store v) (ops : RingCode A) (c : TapeCodec A)
    (valid : Implements K params ops c.write) (fixed : ∀x,(c.write x).length=w) (read : A→R) (alg : ops.Correct read)
    (bits rest : List Bool) (n : ℕ) (form : PortForm A) (acc : A) (s : Store (v+32))
    (f : Frame (w:=w) K params ops c bits s) (raw : s (publicPort v 0)=sourceBytes c (n,form)++rest)
    (initial : s (publicPort v 20)=c.write acc) :
    let t := (factor K).proc.result s
    ∃ z : A,Frame (w:=w) K params ops c bits t ∧ t (publicPort v 0)=rest ∧ t (publicPort v 20)=c.write z ∧
      read z=read acc*weight ops read bits (n,form) := by
  let a := (words K (header 9)).proc.result s
  let b := (FormMachine.program K).proc.result a
  let x := form.foldl (FormMachine.update ops bits) ops.zero
  have source : s (publicPort v 0)=TapeCodec.natural.write n++((TapeCodec.form c).write form++rest) := by
    simpa [sourceBytes,List.append_assoc] using raw
  obtain ⟨mid,cursor,count,keep⟩ := parse K params ops c valid bits ((TapeCodec.form c).write form++rest) s f 9 (by decide) n source
  have h := FormMachine.run K params ops c valid fixed bits rest form a mid.env cursor mid.args mid.width mid.zero
  have frm : Frame (w:=w) K params ops c bits b := ⟨h.env,h.args,h.width,(PacketRowMachine.formFrame K a 3 (by decide)).trans mid.zero⟩
  have cnt : b (publicPort v 9)=List.replicate n true := (PacketRowMachine.formFrame K a 9 (by decide)).trans count
  have prev : b (publicPort v 20)=c.write acc := (PacketRowMachine.formFrame K a 20 (by decide)).trans (keep.trans initial)
  obtain ⟨ff,rem_,answer⟩ := multiply K params ops c valid bits b acc x frm h.current prev
  let z := product ops x (b (publicPort v 9)) acc
  have value : read x=read (ops.formAt bits form) := by simpa [x,alg.1] using FormMachine.value ops read alg bits form ops.zero
  exact ⟨z,ff,rem_.trans h.input,answer,by simp only [z,productRead _ _ alg,cnt,List.length_replicate,value,weight]⟩

end Ssc.D1.SourceMachine


