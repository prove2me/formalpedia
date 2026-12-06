-- Prove2me | Definitions.hex_8c.hex_e7.Def_SscVertexValue
-- name    : SscVertexValue
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:03:11.586354+00:00
-- url     : https://prove2.me/theorems/8ce746c3-00b7-5aa4-9b33-502b038f0a2c
-- title:
--   Boolean entry execution and output
-- statement:
--   For every described circuit or equality entry, the evaluator returns the specified little-endian precision word.

import Definitions.hex_1f.hex_ab.Def_SscCircuitProgram
import Definitions.hex_79.hex_61.Def_SscVertexLookup

namespace Ssc.D1.VertexProof

open Ssc.WordCode Ssc.WordCode.Block Ssc.D1.VertexProgram

def outputWord : ℕ→Bool→List Bool
  | 0,_ => []
  | n+1,b => b::List.replicate n false

theorem interpret (op : Ssc.Entry) (s : Store 20)
    (msg : s description=stream op.encode []) (last : s outBit=[(s wires).getLast?.getD false]) :
    (readPair description equality circuit).proc.result s outBit=[op.eval (s wires)] := by
  have d : outBit≠description := by decide
  have w : wires≠description := by decide
  cases op with
  | equal =>
    have m : s description=false::true::[] := msg
    have h := (pairRun description equality circuit s false true [] m).1
    rw [h]
    simpa [w] using equalCorrect (Function.update s description [])
  | gates p =>
    let rest := stream (encodeCircuit p) []
    have m : s description=true::false::rest := by simpa [Ssc.Entry.encode,stream,symbolBits,rest] using msg
    have h := (pairRun description equality circuit s true false rest m).1
    rw [h]
    let a := Function.update s description rest
    have aw : a wires=s wires := Function.update_of_ne w _ _
    have ad : a description=rest := by simp [a]
    have latest : a outBit=[(a wires).getLast?.getD false] := by simp [a,d,w,last]
    simpa [a,w,Ssc.Entry.eval] using (circuitCorrect p a [] ad latest).1

private abbrev zeros := times prec (Block.push input false)

theorem fillZeros (n : ℕ) (s : Store 20) (co : s prec=List.replicate n true) :
    zeros.proc.result s input=List.replicate n false++s input ∧ zeros.proc.bound s=7*n+3 := by
  induction n generalizing s with
  | zero =>
    have h := Proc.repeat_empty prec (Block.push input false).proc ((Block.push input false).frame prec (by decide))
      s (by simpa using co)
    change zeros.proc.result s=s ∧ zeros.proc.bound s=3 at h
    simp [h.1,h.2]
  | succ n ih =>
    let a := Function.update s prec (List.replicate n true)
    let t := (Block.push input false).proc.result a
    have co' : s prec=true::List.replicate n true := by simpa [List.replicate_succ] using co
    have h := Proc.repeat_step prec (Block.push input false).proc ((Block.push input false).frame prec (by decide)) s true _ co'
    change zeros.proc.result s=zeros.proc.result t ∧ zeros.proc.bound s=_+5+zeros.proc.bound t at h
    have count : t prec=List.replicate n true := ((Block.push input false).frame prec (by decide) a).trans (by simp [a])
    have data : t input=false::s input := by simp [t,a,Block.push,show input≠prec by decide]
    obtain ⟨out,cost⟩ := ih t count
    have append : List.replicate n false++(false::s input)=List.replicate (n+1) false++s input := by
      rw [List.replicate_add]; simp [List.append_assoc]
    refine ⟨?_,?_⟩
    · rw [h.1,out,data,append]
    · have unit : (Block.push input false).proc.bound a=2 := rfl
      have used : zeros.proc.bound s=(Block.push input false).proc.bound a+5+zeros.proc.bound t := h.2
      rw [unit,cost] at used
      omega

theorem writeResult (s : Store 20) (p : ℕ) (b : Bool) (hp : s prec=List.replicate p true) (hv : s outBit=[b]) :
    writeOutput.proc.result s input=outputWord p b := by
  let a := (Block.clear input).proc.result s
  let finalPush := branch outBit (Block.push input false) (Block.push input false) (Block.push input true)
  let nonempty := series [Block.tail prec,zeros,finalPush]
  change (branch prec Block.skip nonempty nonempty).proc.result a input=_
  have ap : a prec=List.replicate p true := ((Block.clear input).frame prec (by decide) s).trans hp
  have av : a outBit=[b] := ((Block.clear input).frame outBit (by decide) s).trans hv
  have empty : a input=[] := by simp [a,Block.clear]
  cases p with
  | zero => simp [Block.branch,ap,Proc.choose,Block.skip,empty,outputWord]
  | succ p =>
    have head : a prec=true::List.replicate p true := by simpa [List.replicate_succ] using ap
    let t := (Block.tail prec).proc.result a
    let u := zeros.proc.result t
    have c : t prec=List.replicate p true := by simp [t,Block.tail,head]
    have ot : t input=[] := ((Block.tail prec).frame input (by decide) a).trans empty
    have ou : u input=List.replicate p false := by simpa [u,ot] using (fillZeros p t c).1
    have uv : u outBit=[b] := (zeros.frame outBit (by decide) t).trans (((Block.tail prec).frame outBit (by decide) a).trans av)
    simp only [Block.branch,Proc.branch_result,head,Proc.choose]
    change finalPush.proc.result u input=_
    cases b <;> simp [finalPush,Block.branch,uv,Proc.choose,Block.push,ou,outputWord]

private theorem noPrecision : prec∉(readPair description equality circuit).writes := by
  simp (disch := decide) [readPair,Block.branch,Block.seq,Block.series,Block.skip,Block.tail,Block.times,
    Block.clear,Block.push,Block.unary,Block.assign,Block.append,Block.storeBit,saveHead,equality,allValue,
    equalityStep,consumeBit,circuit,gate,readBinary,combine,readNegation,readLiteral,getWire] <;> decide

private theorem sixResults (a b c d e f : Code) (s : Store 20) :
    (series [a,b,c,d,e,f]).proc.result s = f.proc.result (e.proc.result (d.proc.result
      (c.proc.result (b.proc.result (a.proc.result s))))) := rfl

theorem evaluatorApply (s : Store 20) (j : Reg) :
    evaluator.result s j = writeOutput.proc.result ((readPair description equality circuit).proc.result
      (selectedRow.proc.result (readArgs.proc.result (rowIndex.proc.result (header.proc.result s))))) j :=
  congrFun (sixResults header rowIndex readArgs selectedRow (readPair description equality circuit) writeOutput s) j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem evaluatorValue (I : Input) (v : Vertex I) (args : List Bool) (op : Ssc.Entry)
    (description_ : (rowAt I v).description=op.encode.flatMap symbolBits) (s : Store 20)
    (word : s input=stream (query I v args) []) :
    VertexProgram.evaluator.result s input=outputWord I.prec (op.eval args) := by
  let a := header.proc.result s
  have hd : HeaderReady I v args a := headerCorrect I v args s word
  let t := rowIndex.proc.result a
  obtain ⟨ti,tx⟩ := readIndex I v args a hd
  let u := readArgs.proc.result t
  have us : u savedRows=stream ((rows I).flatMap rowWord) (stream (trailer I v args) []) :=
    (readArgs.frame savedRows (by decide) t).trans ((rowIndex.frame savedRows (by decide) a).trans hd.saved)
  have ux : u index_=List.replicate (address v) true := (readArgs.frame index_ (by decide) t).trans tx
  have up : u prec=List.replicate I.prec true := (readArgs.frame prec (by decide) t).trans ((rowIndex.frame prec (by decide) a).trans hd.precision)
  obtain ⟨ws,last⟩ := argsCorrect t args ti
  let y := selectedRow.proc.result u
  have d : y description=stream op.encode [] := by
    rw [show y description=(rowAt I v).description from selectDescription I v _ u us ux,description_]; simp [stream]
  have w : y wires=args := (selectedRow.frame wires (by decide) u).trans ws
  have old : y outBit=[(y wires).getLast?.getD false] := by
    rw [w]; exact (selectedRow.frame outBit (by decide) u).trans last
  let code := readPair description equality circuit
  let lastState := code.proc.result y
  have val_ : lastState outBit=[op.eval args] := (interpret op y d old).trans (by rw [w])
  have prec_ : lastState prec=List.replicate I.prec true := (code.frame prec noPrecision y).trans ((selectedRow.frame prec (by decide) u).trans up)
  have final_ := writeResult lastState I.prec (op.eval args) prec_ val_
  dsimp only [lastState,code,y,u,t,a] at final_
  rw [evaluatorApply]
  exact final_

end Ssc.D1.VertexProof


