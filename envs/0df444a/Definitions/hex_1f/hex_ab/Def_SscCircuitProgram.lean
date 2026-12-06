-- Prove2me | Definitions.hex_1f.hex_ab.Def_SscCircuitProgram
-- name    : SscCircuitProgram
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:56.792728+00:00
-- url     : https://prove2.me/theorems/1fab70e7-9253-5308-b066-ee46f485dc0a
-- title:
--   Straight-line circuit and equality execution
-- statement:
--   All gates run in order, including the empty circuit, and the equality routine tests every incident bit.

import Definitions.hex_f6.hex_1b.Def_SscGateProgram

namespace Ssc.D1.VertexProof

open Ssc.WordCode Ssc.WordCode.Block
open Ssc.WordCode.Proc (repeat_step repeat_empty)
open Ssc.D1.VertexProgram

def evaluateWires (g : List Ssc.Gate) (initial : List Bool) :=
  g.foldl (fun w op => w++[op.eval w]) initial

private def allGates : Code := times gates gate

theorem executeGates (program : List Ssc.Gate) (s : Store 20) (rest : List Bool)
    (count : s gates=List.replicate program.length true)
    (encoded : s description=stream (program.flatMap Ssc.Gate.encode) rest)
    (last : s outBit=[(s wires).getLast?.getD false]) :
    let out := allGates.proc.result s
    out wires=evaluateWires program (s wires) ∧ out description=rest ∧
    out outBit=[(evaluateWires program (s wires)).getLast?.getD false] := by
  induction program generalizing s with
  | nil =>
    have h := repeat_empty gates gate.proc (gate.frame gates (by decide)) s (by simpa using count)
    change allGates.proc.result s=s ∧ _ at h
    simp only [h.1]
    exact ⟨rfl,encoded,last⟩
  | cons g gs ih =>
    let a := Function.update s gates (List.replicate gs.length true)
    let t := gate.proc.result a
    have cw : s gates=true::List.replicate gs.length true := by simpa [List.replicate_succ] using count
    have step := repeat_step gates gate.proc (gate.frame gates (by decide)) s true _ cw
    change allGates.proc.result s=allGates.proc.result t ∧ _ at step
    have ad : a description=s description := Function.update_of_ne (by decide) _ _
    have aw : a wires=s wires := Function.update_of_ne (by decide) _ _
    have front : a description=stream g.encode (stream (gs.flatMap Ssc.Gate.encode) rest) := by
      rw [ad,encoded,List.flatMap_cons,stream_append]
    obtain ⟨d,v,w⟩ := gateCorrect a g _ front
    change t description=_ at d
    change t wires=_ at w
    change t outBit=_ at v
    have ct : t gates=List.replicate gs.length true := (gate.frame gates (by decide) a).trans (by simp [a])
    have last' : t outBit=[(t wires).getLast?.getD false] := by simp [v,w]
    have whole := ih t ct d last'
    dsimp only at whole ⊢
    rw [step.1]
    simpa only [evaluateWires,List.foldl_cons,w,aw] using whole

theorem circuitCorrect (c : Ssc.Circuit) (s : Store 20) (rest : List Bool)
    (input : s description=stream (encodeCircuit c) rest)
    (last : s outBit=[(s wires).getLast?.getD false]) :
    let out := circuit.proc.result s
    out outBit=[circuitEval c (s wires)] ∧ out description=rest ∧ out wires=evaluateWires c (s wires) := by
  let p : UnaryReader.Slots 20 := ⟨description,gates,unaryFlag,by decide,by decide,by decide⟩
  let t := (readN description gates).proc.result s
  have word : s description=UnaryReader.encoded c.length (stream (c.flatMap Ssc.Gate.encode) rest) := by
    rw [input,encodeCircuit,stream_append]; rfl
  have shape : t=UnaryReader.frame p s (stream (c.flatMap Ssc.Gate.encode) rest) (List.replicate c.length true) [] :=
    (UnaryReader.read p s c.length _ word).1
  have ct : t gates=List.replicate c.length true := by rw [shape]; apply UnaryReader.fdst
  have cd : t description=stream (c.flatMap Ssc.Gate.encode) rest := by rw [shape]; apply UnaryReader.fsrc
  have tw : t wires=s wires := (readN description gates).frame wires (by decide) s
  have tv : t outBit=s outBit := (readN description gates).frame outBit (by decide) s
  obtain ⟨hw,hd,hv⟩ := executeGates c t rest ct cd (by rw [tv,tw,last])
  change (allGates.proc.result t) outBit=[circuitEval c (s wires)] ∧ (allGates.proc.result t) description=rest ∧
    (allGates.proc.result t) wires=evaluateWires c (s wires)
  rw [tw] at hw hv
  exact ⟨hv,hd,hw⟩

private def eqLoop (b : Bool) : Code := times testCount (equalityStep b) (by cases b <;> decide)

theorem matchWords (expected : Bool) (s : Store 20) (xs : List Bool) (start : Bool)
    (count : s testCount=xs) (w : s wires=xs) (init : s outBit=[start]) :
    (eqLoop expected).proc.result s outBit=[start && xs.all (fun b => b==expected)] := by
  induction xs generalizing s start with
  | nil =>
    have h := repeat_empty testCount (equalityStep expected).proc ((equalityStep expected).frame testCount (by cases expected <;> decide)) s count
    change (eqLoop expected).proc.result s=s ∧ _ at h
    simp [h.1,init]
  | cons x xs ih =>
    let a := Function.update s testCount xs
    let t := (equalityStep expected).proc.result a
    have act := repeat_step testCount (equalityStep expected).proc ((equalityStep expected).frame testCount (by cases expected <;> decide)) s x xs count
    change (eqLoop expected).proc.result s=(eqLoop expected).proc.result t ∧ _ at act
    have av : a outBit=[start] := (Function.update_of_ne (by decide : outBit≠testCount) _ _).trans init
    have aw : a wires=x::xs := (Function.update_of_ne (by decide : wires≠testCount) _ _).trans w
    have tw : t wires=xs ∧ t outBit=[start && (x==expected)] := by
      have ne : wires≠outBit := by decide
      cases x <;> cases expected <;> simp [t,equalityStep,Block.branch,aw,Proc.choose,consumeBit,Block.seq,
        Block.tail,storeRun,ne,Ne.symm ne,av]
    have tc : t testCount=xs := ((equalityStep expected).frame testCount (by cases expected <;> decide) a).trans (by simp [a])
    have sub := ih t (start && (x==expected)) tc tw.1 tw.2
    simpa only [act.1,List.all_cons,Bool.and_assoc] using sub

theorem equalCorrect (s : Store 20) :
    equality.proc.result s outBit=[Ssc.Entry.eval .equal (s wires)] := by
  have allProof (b : Bool) : (allValue b).proc.result s outBit=[(s wires).all (fun x => x==b)] := by
    let a := (storeBit outBit true).proc.result s
    let t := (Block.assign testCount wires).proc.result a
    have vw : wires≠outBit := by decide
    have wc : wires≠testCount := by decide
    have vc : outBit≠testCount := by decide
    have ct : t testCount=s wires := by simp [t,a,Block.assign,storeRun,vw]
    have tw : t wires=s wires := by simp [t,a,Block.assign,storeRun,vw,wc]
    have av : t outBit=[true] := by simp [t,a,Block.assign,storeRun,vc]
    change (eqLoop b).proc.result t outBit=_
    simpa only [Bool.true_and] using matchWords b t (s wires) true ct tw av
  change (Block.branch wires (storeBit outBit true) (allValue false) (allValue true)).proc.result s outBit=_
  cases h : s wires with
  | nil => simp [Block.branch,h,Proc.choose,storeRun,Ssc.Entry.eval]
  | cons b xs => cases b <;> simp [Block.branch,h,Proc.choose,allProof,Ssc.Entry.eval]

end Ssc.D1.VertexProof


