-- Prove2me | Definitions.hex_4c.hex_1f.Def_SscRootFrame
-- name    : SscRootFrame
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:16:24.778596+00:00
-- url     : https://prove2.me/theorems/4c1f9553-5343-5b29-be4b-60ce154e2889
-- title:
--   Building the initial graph frame
-- statement:
--   Starting with the original serialized graph, a polynomial-time routine builds the exact bit representation of the root of the contraction recursion.

import Definitions.hex_e0.hex_c5.Def_SscOriginalSideRun
import Definitions.hex_c8.hex_c0.Def_SscRootInput
import Definitions.hex_26.hex_83.Def_SscGraphRows

namespace Ssc.D1.RootFrame

open WordCode WordCode.WordProcedure OriginalRows RootInput

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def sideCount (side : Bool) : Fin 12 := if side then 5 else 4

private theorem triple (s : Store 3) : s= ![s 0,s 1,s 2] := by funext i; fin_cases i <;> rfl

def three {w} (p : Operation w 3) : Operation w 3 where
  input := p.input
  output := p.output
  body := p.body
  eval s := p.eval ![s 0,s 1,s 2]
  polynomial := p.polynomial
  correct s := (p.correct s).trans (congrArg p.eval (triple _))

private theorem sideResult (side : Bool) (vs : List Descriptor) (tail count : List Bool) (h : count.length=vs.length) :
    let args : Store 3 := ![stream vs tail,count,[side]]
    OriginalSide.data.eval args=rows side 0 vs ∧ OriginalSide.remainder.eval args=tail := by
  let args : Store 3 := ![stream vs tail,count,[side]]
  have run := OriginalSide.result side vs tail (initial 6 args) rfl h rfl
  exact ⟨run.2,run.1⟩

attribute [local irreducible] OriginalSide.data OriginalSide.remainder

def writeSide (side : Bool) : Command 12 27 := sequence [
  bitAt 10 side,call (three OriginalSide.data) 9 ![0,sideCount side,10],appendTo 8 9,
  call (three OriginalSide.remainder) 0 ![0,sideCount side,10]]

theorem written (side : Bool) (vs : List Descriptor) (tail : List Bool) (s : Store 12)
    (raw : s 0=stream vs tail) (count : (s (sideCount side)).length=vs.length) :
    (writeSide side).eval s=
      Function.update (Function.update (Function.update (Function.update s (10:Fin 12) [side]) 9 (rows side 0 vs))
        8 (s 8++rows side 0 vs)) 0 tail := by
  have answers := sideResult side vs tail (s (sideCount side)) count
  cases side <;> simp (disch := decide) [writeSide,three,raw,sideCount,Function.update_of_ne] at answers ⊢ <;>
    rw [answers.1,answers.2]

def numberWords : Command 12 27 := sequence [
  bitAt 11 false,copyTo 8 6,appendTo 8 11,appendTo 8 4,appendTo 8 11,appendTo 8 5,appendTo 8 11]

theorem numbered (s : Store 12) : numberWords.eval s=
    Function.update (Function.update s (11:Fin 12) [false]) 8
      (s 6++[false]++s 4++[false]++s 5++[false]) := by
  funext j; fin_cases j <;> simp (disch := decide) [numberWords,Function.update_of_ne]

def program := sequence [header,numberWords,writeSide false,writeSide true]
def frame := exportWord (n:=1) (t:=11) program 8

def rootWord (I : D1.Input) := TapeCodec.natural.write I.edges++(TapeCodec.natural.write I.left++
  (TapeCodec.natural.write I.right++(rows false 0 (leftRows I)++rows true 0 (rightRows I))))

theorem generated (s : Store 12) (I : D1.Input) (raw : s 0=(encode I).flatMap symbolBits) :
    program.eval s 8=rootWord I := by
  let left_ := leftRows I
  let right_ := rightRows I
  have lenL : left_.length=I.left := by simp [left_,leftRows,descriptors]
  have lenR : right_.length=I.right := by simp [right_,rightRows,descriptors]
  have h := headerResult s _ _ _ _ _ _ _ (raw.trans (original I))
  simp only [program,seq_cons,seq_nil,h,numbered]
  rw [written false left_ (stream right_ []) _ (by rfl) (by change (List.replicate I.left true).length=left_.length; rw [List.length_replicate,lenL])]
  rw [written true right_ [] _ (by rfl) (by change (List.replicate I.right true).length=right_.length; rw [List.length_replicate,lenR])]
  simp [rootWord,fields,TapeCodec.natural,left_,right_,List.append_assoc,Function.update_of_ne]

def refs (I : D1.Input) (d k : ℕ) : (Fin I.left ⊕ Fin I.right)→VertexRecord I.left I.right d k :=
  Sum.elim .left .right

private theorem rowIndices {n e} (side : Bool) (ps : Fin n→List (Fin e)) (desc : Fin n→List Bool)
    (vs : List (Fin n)) (start : ℕ) (order : vs.map Fin.val=List.range' start vs.length) :
    rows side start (descriptors vs ps desc)=vs.flatMap (fun i=>row side i.val ((ps i).map Fin.val,desc i)) := by
  induction vs generalizing start with
  | nil => rfl
  | cons i vs ih =>
    simp only [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at order
    change row side start _++rows side (start+1) (descriptors vs ps desc)=row side i.val _++_
    rw [ih (start+1) order.2,order.1]
    rfl

private theorem vertexRows {n e} (side : Bool) (ps : Fin n→List (Fin e)) (desc : Fin n→List Bool) :
    rows side 0 (descriptors (List.finRange n) ps desc)=
      (List.finRange n).flatMap (fun i=>row side i.val ((ps i).map Fin.val,desc i)) := by
  refine rowIndices _ _ _ _ _ ?_
  simp [←List.range_eq_range']

theorem exactFrame {d} (k : ℕ) (I : D1.Input) (entry : Entry I) (w : Fin (d+1)→Bool)
    (mon : (wordPolynomial (R:=ℤ) w).Monic) : rootWord I=(GraphRows.root k I entry w mon).frameBits (refs I d k) := by
  simp only [rootWord,leftRows,rightRows,vertexRows,PortNetwork.frameBits,GraphRows.root,refs,
    Sum.elim_inl,Sum.elim_inr,VertexRecord.withPorts,VertexRecord.write,row,OriginalRows.ports,OriginalPorts.packed,
    List.flatMap_map,List.length_map,Function.comp_def,List.append_assoc]
  rfl

end Ssc.D1.RootFrame


