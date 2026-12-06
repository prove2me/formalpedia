-- Prove2me | Definitions.hex_7f.hex_0b.Def_SscVertexRowProgram
-- name    : SscVertexRowProgram
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:54.747859+00:00
-- url     : https://prove2.me/theorems/7f0bf939-a441-5796-b307-0924ac0a6750
-- title:
--   Vertex table record parsing
-- statement:
--   A row reader consumes the ordered ports and the self-delimiting description of an actual vertex record.

import Definitions.hex_f6.hex_1b.Def_SscGateProgram

namespace Ssc.D1.VertexProof

open Ssc.WordCode Ssc.D1.VertexProgram
open Ssc.WordCode.Block

def Reads (b : Code) (symbols : List Symbol) : Prop :=
  ∀ s rest, s input=stream symbols rest → b.proc.result s input=rest

theorem field {src dst : Reg} (hd : src≠dst) (hs : src≠unaryFlag) (hf : dst≠unaryFlag)
    (s : Store 20) (n : ℕ) (rest : List Bool) (h : s src=stream (Ssc.unary n) rest) :
    let p := readN src dst hd hs hf
    p.proc.result s src=rest ∧ p.proc.result s dst=List.replicate n true ∧
    p.proc.bound s=2*(s dst).length+2*(s unaryFlag).length+13*n+27 := by
  let slots : UnaryReader.Slots 20 := ⟨src,dst,unaryFlag,hd,hs,hf⟩
  obtain ⟨state,time⟩ := UnaryReader.read slots s n rest h
  dsimp only
  change (UnaryReader.program slots).result s src=_ ∧ (UnaryReader.program slots).result s dst=_ ∧ _
  rw [state]
  exact ⟨UnaryReader.fsrc slots s _ _ _,UnaryReader.fdst slots s _ _ _,time⟩

theorem numbers (n : ℕ) : Reads discardNumber (Ssc.unary n) := by
  intro s rest h
  exact (field (src:=input) (dst:=junk) (by decide) (by decide) (by decide) s n rest h).1

theorem manyReads {α : Type} (counter : Reg) (body : Code) (valid : counter∉body.writes) (nc : input≠counter)
    (code : α→List Symbol) (item : ∀ x, Reads body (code x)) (xs : List α) (s : Store 20) (rest : List Bool)
    (count : s counter=List.replicate xs.length true) (src : s input=stream (xs.flatMap code) rest) :
    (times counter body valid).proc.result s input=rest := by
  induction xs generalizing s with
  | nil =>
    have h := Proc.repeat_empty counter body.proc (body.frame counter valid) s (by simpa using count)
    change (times counter body valid).proc.result s=s ∧ _ at h
    exact (congrFun h.1 input).trans src
  | cons x xs ih =>
    let a := Function.update s counter (List.replicate xs.length true)
    let t := body.proc.result a
    have co : s counter=true::List.replicate xs.length true := by simpa [List.replicate_succ] using count
    have prefix_ : a input=stream (code x) (stream (xs.flatMap code) rest) := by
      have eq : a input=s input := Function.update_of_ne nc _ _
      rw [eq,src,List.flatMap_cons,stream_append]
    have next : t input=stream (xs.flatMap code) rest := item x a _ prefix_
    have smaller : t counter=List.replicate xs.length true := (body.frame counter valid a).trans (by simp [a])
    have run := Proc.repeat_step counter body.proc (body.frame counter valid) s true _ co
    change (times counter body valid).proc.result s=(times counter body valid).proc.result t ∧ _ at run
    rw [run.1]
    exact ih t smaller next

abbrev portsPart {e : ℕ} (ports : List (Fin e)) : List Symbol :=
  Ssc.unary ports.length ++ ports.flatMap (fun i=>Ssc.unary i.val)

theorem rowStart {e : ℕ} (port : List (Fin e)) (bits : List Bool) (s : Store 20) (rest : List Bool)
    (h : s input=stream (encodeTensorVertex port bits) rest) :
    let t := rowPrefix.proc.result s
    t input=stream (bits.map bit) rest ∧ t width=List.replicate bits.length true := by
  let payload := stream (bits.map bit) rest
  let sizes := stream (Ssc.unary bits.length) payload
  let indices := stream (port.flatMap (fun i=>Ssc.unary i.val)) sizes
  have hh : s input=stream (Ssc.unary port.length) indices := by simpa only [encodeTensorVertex,stream_append] using h
  let a := (readN input arity).proc.result s
  obtain ⟨ai,ac,_⟩ := field (src:=input) (dst:=arity) (by decide) (by decide) (by decide) s port.length indices hh
  let b := (times arity discardNumber).proc.result a
  have middle : b input=sizes := manyReads arity discardNumber (by decide) (by decide) (fun i : Fin e => Ssc.unary i.val)
    (fun i=>numbers i.val) port a sizes ac ai
  have last := field (src:=input) (dst:=width) (by decide) (by decide) (by decide) b bits.length payload middle
  exact ⟨last.1,last.2.1⟩

theorem stream_length (w : List Symbol) : (w.flatMap symbolBits).length=2*w.length := by
  have h := Ssc.StackCode.binary_length w
  simpa [Ssc.StackCode.binaryTape] using h

theorem skipVertex {e : ℕ} (port : List (Fin e)) (bits : List Bool) : Reads skipRow (encodeTensorVertex port bits) := by
  intro s rest src
  let a := rowPrefix.proc.result s
  obtain ⟨h,c⟩ := rowStart port bits s rest src
  change a input=stream (bits.map bit) rest at h
  change a width=List.replicate bits.length true at c
  change (times width dropSymbol).proc.result a input=rest
  rw [(skipBits a).1,h,c]
  simp only [List.length_replicate,stream]
  have len : ((bits.map bit).flatMap symbolBits).length=2*bits.length := (stream_length (bits.map bit)).trans (by simp only [List.length_map])
  rw [←len,List.drop_append_length]

end Ssc.D1.VertexProof


