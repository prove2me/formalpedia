-- Prove2me | Definitions.hex_bd.hex_9f.Def_SscWireReader
-- name    : SscWireReader
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:10.514716+00:00
-- url     : https://prove2.me/theorems/bd9f8f85-c210-5aff-ad5c-cf6a707959e6
-- title:
--   Circuit operand lookup
-- statement:
--   The fixed program selects either an input wire or an earlier gate output, including out-of-range operands.

import Definitions.hex_47.hex_66.Def_SscBooleanEvalMachine

namespace Ssc.D1.VertexProof

open Ssc.WordCode Ssc.WordCode.Proc
open Ssc.WordCode.Block (seq series times)
open Ssc.D1.VertexProgram

theorem zeroHead (x y : Reg) (s : Store 20) :
    (saveHead x y).proc.result s=Function.update s y [(s x).headD false] ∧
    (saveHead x y).proc.bound s=2*(s y).length+9 := by
  cases hx : s x with
  | nil => simp [saveHead,Block.branch,Proc.choose,Block.storeBit,Block.seq,Block.push,Block.clear,hx]
  | cons b xs =>
    cases b <;> simp [saveHead,Block.branch,Proc.choose,Block.storeBit,Block.seq,Block.push,Block.clear,hx]

theorem countedShift {v} (counter src : Fin v) (hsc : src≠counter) (body : Block v)
    (safe : counter∉body.writes) (stride cost : ℕ)
    (changes : ∀ s, body.proc.result s src=(s src).drop stride)
    (price : ∀ s, body.proc.bound s=cost) (s : Store v) :
    let code := (times counter body safe).proc
    let n := (s counter).length
    code.result s src=(s src).drop (n*stride) ∧ code.result s counter=[] ∧ code.bound s=(cost+5)*n+3 := by
  generalize eq : (s counter).length=n
  dsimp only
  induction n generalizing s with
  | zero =>
    have nil_ : s counter=[] := List.length_eq_zero_iff.mp eq
    have h := repeat_empty counter body.proc (body.frame counter safe) s nil_
    change (times counter body safe).proc.result s=s ∧ (times counter body safe).proc.bound s=3 at h
    simp [h.1,h.2,nil_]
  | succ n ih =>
    cases hc : s counter with
    | nil => simp [hc] at eq
    | cons b xs =>
      let a := Function.update s counter xs
      let next := body.proc.result a
      have rest : next counter=xs := (body.frame counter safe a).trans (by simp [a])
      have source : next src=(s src).drop stride := by simp [next,changes,a,hsc]
      have len : xs.length=n := by simpa [hc] using eq
      have tail := ih next (by simp [rest,len])
      have h := repeat_step counter body.proc (body.frame counter safe) s b xs hc
      change (times counter body safe).proc.result s=(times counter body safe).proc.result next ∧
        (times counter body safe).proc.bound s=body.proc.bound a+5+(times counter body safe).proc.bound next at h
      simp only [h.1,h.2,price,tail.1,tail.2.1,tail.2.2,hc,rest,source,List.length_cons,len,List.drop_drop]
      constructor
      · congr 1 <;> ring
      · constructor
        · trivial
        · ring

theorem skipIndex (s : Store 20) :
    let after := (times index_ (Block.tail suffix)).proc
    after.result s suffix=(s suffix).drop (s index_).length ∧
    after.result s index_=[] ∧ after.bound s=7*(s index_).length+3 := by
  have h := countedShift index_ suffix (by decide) (Block.tail suffix) (by decide) 1 2
    (fun a => by simp [Block.tail,List.drop_one]) (fun _=>rfl) s
  simpa using h

theorem skipBits (s : Store 20) :
    let after := (times width dropSymbol).proc
    after.result s input=(s input).drop (2*(s width).length) ∧
    after.result s width=[] ∧ after.bound s=9*(s width).length+3 := by
  have h := countedShift width input (by decide) dropSymbol (by decide) 2 4 (fun a => by
    simp [dropSymbol,Block.seq,Block.tail,←List.drop_one,List.drop_drop]) (fun _=>rfl) s
  simpa [Nat.mul_comm] using h

private abbrev addr : UnaryReader.Slots 20 := ⟨description,index_,unaryFlag,by decide,by decide,by decide⟩

theorem getWire_correct (dst : Reg) (s : Store 20) (i : ℕ) (rest : List Bool)
    (stream : s description=UnaryReader.encoded i rest) :
    let after := (getWire dst).proc.result s
    after dst=[(s wires)[i]?.getD false] ∧ (dst≠description → after description=rest) ∧
    (dst≠wires → after wires=s wires) := by
  let t := (readN description index_).proc.result s
  have shape : t=UnaryReader.frame addr s rest (List.replicate i true) [] := (UnaryReader.read addr s i rest stream).1
  have td : t description=rest := by rw [shape]; apply UnaryReader.fsrc
  have ti : t index_=List.replicate i true := by rw [shape]; apply UnaryReader.fdst
  have tw : t wires=s wires := (readN description index_).frame wires (by decide) s
  let b := (Block.assign suffix wires).proc.result t
  have bs : b suffix=s wires := by simp [b,Block.assign,tw]
  have bi : b index_=List.replicate i true := by
    exact ((Block.assign suffix wires).frame index_ (by decide) t).trans ti
  let seek := times index_ (Block.tail suffix)
  let d := seek.proc.result b
  have ds : d suffix=(s wires).drop i := by simpa [d,seek,bs,bi] using (skipIndex b).1
  have dd : d description=rest := by
    exact (seek.frame description (by decide) b).trans (((Block.assign suffix wires).frame description (by decide) t).trans td)
  have dw : d wires=s wires := by
    exact (seek.frame wires (by decide) b).trans (((Block.assign suffix wires).frame wires (by decide) t).trans tw)
  change (saveHead suffix dst).proc.result d dst=_ ∧ _ ∧ _
  have out := (zeroHead suffix dst d).1
  have wh : (d suffix).headD false=(s wires)[i]?.getD false := by
    rw [ds]
    simp [List.headD_eq_head?_getD,List.head?_drop]
  refine ⟨?_,?_,?_⟩
  · rw [out,Function.update_self,wh]
  · intro h
    change (saveHead suffix dst).proc.result d description=_
    simp [out,Ne.symm h,dd]
  · intro h
    change (saveHead suffix dst).proc.result d wires=_
    simp [out,Ne.symm h,dw]

end Ssc.D1.VertexProof


