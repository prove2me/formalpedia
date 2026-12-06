-- Prove2me | Definitions.hex_79.hex_61.Def_SscVertexLookup
-- name    : SscVertexLookup
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:49.165908+00:00
-- url     : https://prove2.me/theorems/796179d6-128d-58a7-a73d-7e76dbf54204
-- title:
--   Access by side and row index
-- statement:
--   The reader uses the exact row order to select the description of the addressed vertex.

import Definitions.hex_1d.hex_16.Def_SscVertexHeader
import Definitions.hex_0e.hex_f1.Def_SscVertexBits

namespace Ssc.D1.VertexProof

open Ssc.WordCode Ssc.WordCode.Block Ssc.D1.VertexProgram

theorem readIndex (I : Input) (v : Vertex I) (args : List Bool) (s : Store 20) (h : HeaderReady I v args s) :
    rowIndex.proc.result s input=stream (args.map bit) [] ∧
    rowIndex.proc.result s index_=List.replicate (address v) true := by
  let payload := stream (args.map bit) []
  let field_ := stream (Ssc.unary (num v)) payload
  let a := Function.update s input field_
  have first : s input=side v::(!(side v))::field_ := by
    rw [h.input_,trailer,stream_bit,stream_append]
  have run := (pairRun input (readN input index_) (seq (readN input index_) (Block.append index_ leftCount)) s
    (side v) (!(side v)) field_ first).1
  change rowIndex.proc.result s=(if side v then seq (readN input index_) (Block.append index_ leftCount) else readN input index_).proc.result a at run
  let t := (readN input index_).proc.result a
  obtain ⟨ti,tx,_⟩ := field (src:=input) (dst:=index_) (by decide) (by decide) (by decide) a (num v) payload
    (by simp [a,field_])
  change t input=payload at ti
  change t index_=_ at tx
  have tl : t leftCount=List.replicate I.left true := by
    exact ((readN input index_).frame leftCount (by decide) a).trans
      ((Function.update_of_ne (by decide : leftCount≠input) _ _).trans h.left)
  rw [run]
  cases v with
  | inl i => exact ⟨ti,tx⟩
  | inr i =>
    change (Block.append index_ leftCount).proc.result t input=payload ∧
      (Block.append index_ leftCount).proc.result t index_=List.replicate (I.left+i.val) true
    refine ⟨((Block.append index_ leftCount).frame input (by decide) t).trans ti,?_⟩
    simp [Block.append,tx,tl,num,Nat.add_comm]

private theorem splitOfFn {α : Type} {n : ℕ} (f : Fin n→α) (i : Fin n) :
    ∃ pre post, List.ofFn f=pre++(f i::post) ∧ pre.length=i.val := by
  let all := List.ofFn f
  have h : i.val<all.length := by simpa [all] using i.isLt
  refine ⟨all.take i.val,all.drop (i.val+1),?_,?_⟩
  · have decomp := List.take_append_drop i.val all
    rw [List.drop_eq_getElem_cons h] at decomp
    simpa [all] using decomp.symm
  · simp [all,Nat.min_eq_left i.isLt.le]

theorem rowSplit (I : Input) (v : Vertex I) :
    ∃ pre post, rows I=pre++rowAt I v::post ∧ pre.length=address v := by
  cases v with
  | inl i =>
    obtain ⟨a,b,h,len⟩ := splitOfFn (fun j : Fin I.left=> (⟨I.leftPort j,I.leftDescription j⟩ : Reader.Row I.edges)) i
    refine ⟨a,b++rightRows I,?_,len⟩
    change List.ofFn _++rightRows I=_; rw [h]; simp [List.append_assoc,rowAt]
  | inr i =>
    obtain ⟨a,b,h,len⟩ := splitOfFn (fun j : Fin I.right=> (⟨I.rightPort j,I.rightDescription j⟩ : Reader.Row I.edges)) i
    refine ⟨leftRows I++a,b,?_,?_⟩
    · change leftRows I++List.ofFn _=_; rw [h]; simp [List.append_assoc,rowAt]
    · simp [leftRows,len,address]

theorem selectDescription (I : Input) (v : Vertex I) (rest : List Bool) (s : Store 20)
    (saved : s savedRows=stream ((rows I).flatMap rowWord) rest)
    (idx : s index_=List.replicate (address v) true) :
    selectedRow.proc.result s description=(rowAt I v).description := by
  obtain ⟨pre,post,decomp,len⟩ := rowSplit I v
  let a := (Block.assign input savedRows).proc.result s
  have ac : a index_=List.replicate pre.length true :=
    ((Block.assign input savedRows).frame index_ (by decide) s).trans (by rw [idx,len])
  let after := stream ((rowAt I v::post).flatMap rowWord) rest
  have ai : a input=stream (pre.flatMap rowWord) after := by
    simp [a,Block.assign,saved,decomp,List.flatMap_append,stream_append,after]
  let b := (times index_ skipRow).proc.result a
  have bi : b input=after := manyReads index_ skipRow (by decide) (by decide) rowWord
    (fun r=>skipVertex r.ports r.description) pre a after ac ai
  let tail_ := stream (post.flatMap rowWord) rest
  have actual : b input=stream (rowWord (rowAt I v)) tail_ := by rw [bi]; simp only [after,tail_,List.flatMap_cons,stream_append]
  obtain ⟨bp,bs⟩ := rowStart (rowAt I v).ports (rowAt I v).description b tail_ actual
  exact selectedPayload (rowPrefix.proc.result b) (rowAt I v).description tail_ bs bp

end Ssc.D1.VertexProof


