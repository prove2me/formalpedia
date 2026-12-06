-- Prove2me | Definitions.hex_f6.hex_1b.Def_SscGateProgram
-- name    : SscGateProgram
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:30.087453+00:00
-- url     : https://prove2.me/theorems/f61b2683-0679-5d61-a055-20ee4dcab0e3
-- title:
--   Gate execution on encoded inputs
-- statement:
--   Gate decoding and execution consume the actual encoded bits and append exactly the gate's Boolean output.

import Definitions.hex_bd.hex_9f.Def_SscWireReader

namespace Ssc.D1.VertexProof

open Ssc.WordCode Ssc.D1.VertexProgram
open Ssc.WordCode.Proc (choose)
open Ssc.WordCode.Block (readPair)

def stream (symbols : List Symbol) (rest : List Bool) := symbols.flatMap symbolBits++rest

theorem stream_append (a b : List Symbol) (r : List Bool) : stream (a++b) r=stream a (stream b r) := by
  simp [stream,List.append_assoc]

theorem stream_bit (x : Bool) (w : List Symbol) (r : List Bool) :
    stream (bit x::w) r=x::(!x)::stream w r := by cases x <;> simp [stream,bit,symbolBits]

theorem pairRun (src : Reg) (z o : Code) (s : Store 20) (x y : Bool) (rest : List Bool)
    (h : s src=x::y::rest) :
    let b := if x then o else z
    let t := Function.update s src rest
    (readPair src z o).proc.result s=b.proc.result t ∧ (readPair src z o).proc.bound s=8+b.proc.bound t := by
  cases x <;> simp [readPair,Block.branch,Block.seq,Block.tail,h,choose,Nat.add_comm] <;> omega

theorem storeRun (dst : Reg) (x : Bool) (s : Store 20) : (Block.storeBit dst x).proc.result s=Function.update s dst [x] := by
  simp [Block.storeBit,Block.seq,Block.clear,Block.push]

def Computes (code : Code) (msg : List Symbol) (f : List Bool→Bool) : Prop :=
  ∀ s rest, s description=stream msg rest →
    let u := code.proc.result s
    u description=rest ∧ u wires=s wires ∧ u outBit=[f (s wires)]

theorem tag (z o : Code) (b : Bool) (m : List Symbol) (f : List Bool→Bool)
    (h : Computes (if b then o else z) m f) : Computes (readPair description z o) (bit b::m) f := by
  intro s rest hs
  rw [stream_bit] at hs
  let t := Function.update s description (stream m rest)
  have act := (pairRun description z o s b (!b) (stream m rest) hs).1
  change (readPair description z o).proc.result s=(if b then o else z).proc.result t at act
  have spec := h t rest (by simp [t])
  have same : t wires=s wires := Function.update_of_ne (by decide) _ _
  dsimp only at spec ⊢
  rw [act]
  simpa [same] using spec

theorem literal (b : Bool) : Computes readLiteral [bit b] (fun _=>b) := by
  apply tag _ _ b [] (fun _=>b)
  intro s rest hs
  have hd : description≠outBit := by decide
  have hw : wires≠outBit := by decide
  cases b <;> simp [storeRun,stream,hd,hw] at hs ⊢ <;> exact hs

theorem neg (i : ℕ) : Computes readNegation (unary i) (fun w=> !(w[i]?.getD false)) := by
  intro s rest hs
  let t := (getWire leftValue).proc.result s
  obtain ⟨arg,ds,ws⟩ := getWire_correct leftValue s i rest hs
  change t leftValue=_ at arg
  have td : t description=rest := ds (by decide)
  have tw : t wires=s wires := ws (by decide)
  let select : Code := Block.branch leftValue (Block.storeBit outBit true) (Block.storeBit outBit true) (Block.storeBit outBit false)
  change select.proc.result t description=rest ∧ select.proc.result t wires=s wires ∧ select.proc.result t outBit=_
  have dec : description≠outBit := by decide
  have we : wires≠outBit := by decide
  cases h : (s wires)[i]?.getD false <;> simp [select,Block.branch,arg,h,choose,storeRun,dec,we,td,tw]

theorem binary (isOr : Bool) (i j : ℕ) :
    Computes (readBinary isOr) (unary i++unary j) (fun w => if isOr then w[i]?.getD false || w[j]?.getD false
      else w[i]?.getD false && w[j]?.getD false) := by
  intro s rest hs
  rw [stream_append] at hs
  let t := (getWire leftValue).proc.result s
  obtain ⟨arg0,ds0,ws0⟩ := getWire_correct leftValue s i (stream (unary j) rest) hs
  change t leftValue=_ at arg0
  have td : t description=stream (unary j) rest := ds0 (by decide)
  have tw : t wires=s wires := ws0 (by decide)
  let u := (getWire rightValue).proc.result t
  obtain ⟨arg1,ds1,ws1⟩ := getWire_correct rightValue t j rest td
  change u rightValue=_ at arg1
  rw [tw] at arg1
  have ud : u description=rest := ds1 (by decide)
  have uw : u wires=s wires := (ws1 (by decide)).trans tw
  have ul : u leftValue=[(s wires)[i]?.getD false] := ((getWire rightValue).frame leftValue (by decide) t).trans arg0
  change (combine isOr).proc.result u description=rest ∧ (combine isOr).proc.result u wires=s wires ∧
    (combine isOr).proc.result u outBit=_
  have dec : description≠outBit := by decide
  have we : wires≠outBit := by decide
  cases isOr <;> cases ha : (s wires)[i]?.getD false <;> cases hb : (s wires)[j]?.getD false <;>
    simp [combine,Block.branch,ul,ha,hb,choose,Block.assign,arg1,storeRun,dec,we,ud,uw]

def opCode : Code :=
  readPair description (readPair description readLiteral readNegation) (readPair description (readBinary false) (readBinary true))

theorem decode (g : Ssc.Gate) : Computes opCode g.encode g.eval := by
  cases g with
  | lit b =>
    exact tag _ _ false _ _ (tag _ _ false _ _ (literal b))
  | neg i =>
    exact tag _ _ false _ _ (tag _ _ true _ _ (neg i))
  | conj i j =>
    exact tag _ _ true _ _ (tag _ _ false _ _ (binary false i j))
  | disj i j =>
    exact tag _ _ true _ _ (tag _ _ true _ _ (binary true i j))

theorem gateCorrect (s : Store 20) (g : Ssc.Gate) (rest : List Bool) (hs : s description=stream g.encode rest) :
    let u := gate.proc.result s
    u description=rest ∧ u outBit=[g.eval (s wires)] ∧ u wires=s wires++[g.eval (s wires)] := by
  let t := opCode.proc.result s
  obtain ⟨hd,hw,hv⟩ := decode g s rest hs
  change t description=rest at hd
  change t wires=s wires at hw
  change t outBit=_ at hv
  change (Block.append wires outBit).proc.result t description=rest ∧ (Block.append wires outBit).proc.result t outBit=_ ∧
    (Block.append wires outBit).proc.result t wires=_
  have dv : description≠wires := by decide
  have vw : outBit≠wires := by decide
  simp [Block.append,dv,vw,hd,hw,hv]

end Ssc.D1.VertexProof


