-- Prove2me | Definitions.hex_0a.hex_2b.Def_SscTapeCall
-- name    : SscTapeCall
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:24:05.362936+00:00
-- url     : https://prove2.me/theorems/0a2b37f3-0ad8-5e22-9d48-29cd55849c15
-- title:
--   Save and restore the caller's word
-- statement:
--   Implement archival of a private word across a call and prove exact restoration of the public registers.

import Definitions.hex_66.hex_5f.Def_SscTapeTaskWord

namespace Ssc.TapeCall

open WordCode WordFunction WordProcedure WordRecords Resources TapeTask StackCode
open OAI.Algorithms.SubexponentialSAT

def saved {v : ℕ} (index : Fin v) (s : State) (memo : List Bool) : Store v :=
  Function.update (SharedRegisters.bank v s) index memo

theorem savedScratch {v w : ℕ} (hv : 3≤v) (index : Fin v) (s : State) (memo : List Bool) :
    initial w (saved index s memo)=saved (visible v w index) s memo := by
  funext j
  refine Fin.addCases (m:=v) (n:=w) (fun i=>?_) (fun i=>?_) j
  · change initial w _ (visible v w i)=saved (visible v w index) s memo (visible v w i)
    rw [initialInput]
    by_cases eq : i=index
    · subst i; simp [saved]
    · have diff := (visible v w).injective.ne eq
      simp only [saved,Function.update_of_ne eq,Function.update_of_ne diff]
      rfl
  · change initial w _ (scratch v w i)=saved (visible v w index) s memo (scratch v w i)
    rw [initialScratch,saved,Function.update_of_ne (Ne.symm (separate index i)),SharedRegisters.blank]
    exact hv.trans (Nat.le_add_right v i.val)

theorem memoryless {v} (index : Fin v) (large : 3 ≤ index.val) (s : State) :
    saved index s []=SharedRegisters.bank v s := by
  unfold saved
  rw [←SharedRegisters.blank s index large,Function.update_eq_self]

theorem setPublic {v} (j : Fin v) (i : Fin 3) (valid : j.val=i.val) (s : State) (x : List Bool) :
    Function.update (SharedRegisters.bank v s) j x=SharedRegisters.bank v (Function.update s i x) := by
  funext k
  by_cases hit : k=j
  · subst k; rw [Function.update_self,SharedRegisters.small _ _ (valid ▸ i.isLt)]
    have eq : (⟨j.val,valid ▸ i.isLt⟩ : Fin 3)=i := Fin.ext valid
    rw [eq,Function.update_self]
  · rw [Function.update_of_ne hit]
    by_cases small : k.val<3
    · rw [SharedRegisters.small _ _ small,SharedRegisters.small _ _ small,Function.update_of_ne]
      intro same; exact hit (Fin.ext ((congrArg Fin.val same).trans valid.symm))
    · rw [SharedRegisters.blank _ _ (Nat.le_of_not_gt small),SharedRegisters.blank _ _ (Nat.le_of_not_gt small)]

theorem writeAt {v} (index j : Fin v) (i : Fin 3) (valid : j.val=i.val) (diff : j≠index) (s : State)
    (memo x : List Bool) :
    Function.update (saved index s memo) j x=saved index (Function.update s i x) memo := by
  unfold saved
  rw [Function.update_comm diff.symm,setPublic j i valid]

theorem visibleWord {v} (index j : Fin v) (i : Fin 3) (valid : j.val=i.val) (diff : j≠index)
    (s : State) (memo : List Bool) : saved index s memo j=s i := by
  unfold saved; rw [Function.update_of_ne diff,SharedRegisters.small _ _ (valid ▸ i.isLt)]
  congr 1; exact Fin.ext valid

def joiner : Routine (fun s : Store 2=>framed (s 0) (s 1)) := framedWord (argument 0) (argument 1)
def workspace := max 8 joiner.width

def archive {v : ℕ} (wide : 3≤v) (index : Fin v) : Command v workspace :=
  let first : Fin v := ⟨0,by omega⟩
  (call (restOp.place (Fin.castLEEmb (le_max_left 8 joiner.width))) index ![first]).thenDo
    (call (headOp.place (Fin.castLEEmb (le_max_left 8 joiner.width))) first ![first])

def restore {v : ℕ} (wide : 3≤v) (index : Fin v) : Command v workspace :=
  let first : Fin v := ⟨0,by omega⟩
  (call (joiner.op.place (Fin.castLEEmb (le_max_right 8 joiner.width))) first ![first,index]).thenDo (clearAt index)

abbrev wrapped (s : State) (memo : List Bool) := Function.update s 0 (framed (s 0) memo)

theorem archiveValue {v} (wide : 3≤v) (index : Fin v) (hi : 3 ≤ index.val) (s : State) (memo : List Bool) :
    (archive wide index).eval (SharedRegisters.bank v (wrapped s memo))=saved index s memo := by
  let j : Fin v := ⟨0,by omega⟩
  have dif : j≠index := fun eq=>by have h := congrArg Fin.val eq; change 0=index.val at h; omega
  have first : SharedRegisters.bank v (wrapped s memo) j=framed (s 0) memo := by
    rw [SharedRegisters.small _ _ (by decide : 0<3)]; exact Function.update_self ..
  simp only [archive,then_eval,call_eval,Operation.place,restOp,headOp,operation]
  let base := SharedRegisters.bank v (wrapped s memo)
  change Function.update (Function.update base index (rest (base j))) j
    (start ((Function.update base index (rest (base j))) j))=_
  change base j=framed (s 0) memo at first
  rw [Function.update_of_ne dif,first,(split ..).1,(split ..).2]
  rw [show Function.update base index memo=saved index (wrapped s memo) memo from rfl,
    writeAt index j 0 rfl dif]
  simp only [wrapped,Function.update_idem,Function.update_eq_self]

theorem restoreValue {v} (wide : 3≤v) (index : Fin v) (hi : 3 ≤ index.val) (s : State) (memo : List Bool) :
    (restore wide index).eval (saved index s memo)=SharedRegisters.bank v (wrapped s memo) := by
  let j : Fin v := ⟨0,by omega⟩
  have dif : j≠index := fun eq=>by have h := congrArg Fin.val eq; change 0=index.val at h; omega
  have first : saved index s memo j=s 0 := visibleWord index j 0 rfl dif s memo
  have hidden : saved index s memo index=memo := Function.update_self ..
  simp only [restore,then_eval,call_eval,clearAt_eval,Operation.place,joiner.runs]
  change Function.update (Function.update (saved index s memo) j (framed (saved index s memo j) (saved index s memo index))) index []=_
  rw [first,hidden,writeAt index j 0 rfl dif]
  unfold saved
  rw [Function.update_idem,←SharedRegisters.blank (wrapped s memo) index hi,Function.update_eq_self]

theorem staticRun {v w} (cmd : Command v w) : ∃d,∀B (s : Store v),2≤B → Fits s B →
    ∃t≤B^d,(Workflow.word cmd.code.proc).Returns (B^d) (ListRegisterProgram.wordStore (initial w s)) t
      (ListRegisterProgram.wordStore (initial w (cmd.eval s))) := by
  obtain ⟨d,measure⟩ := Workflow.Bracket.measure _ cmd.polynomial
  let N := Bound.size
  let cost := Bound.add (.add (.mul (.const (v+w+3)) (.add N (.const 1))) (Workflow.Bracket.powerOf N d)) (.const 1)
  obtain ⟨e,limit⟩ := cost.power
  refine ⟨e,?_⟩
  intro B s big fit
  let z := initial w s
  have room : Fits z B := by
    intro i; refine Fin.addCases (m:=v) (n:=w) (fun j=>?_) (fun j=>?_) i
    · change (initial w s (visible v w j)).length≤B; rw [initialInput]; exact fit _
    · change (initial w s (scratch v w j)).length≤B; rw [initialScratch]; exact Nat.zero_le _
  have time_ := (measure B z big room).1
  have c := packedSize z room
  have price : (v+w+3)*(B+1)+B^d+1≤B^e := by simpa only [cost,N,Bound.eval,Workflow.Bracket.powerOfEval] using limit B big
  obtain ⟨t,ht,tr⟩ := Workflow.wordReturns cmd.code.proc z (B:=B^e) (by omega)
  have same : cmd.code.proc.result z=initial w (cmd.eval s) := by
    have inputs : z ∘ visible v w=s := funext (initialInput _)
    have out := cmd.result z
    rw [inputs] at out
    funext i; refine Fin.addCases (m:=v) (n:=w) (fun j=>?_) (fun j=>?_) i
    · change _=initial w _ (visible v w j); rw [initialInput]; exact congrFun out j
    · have empty := cmd.released z j
      change _≤(initial w s (scratch v w j)).length at empty
      rw [initialScratch] at empty
      change _=initial w _ (scratch v w j); rw [initialScratch]
      exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero empty)
  exact ⟨t,by omega,same ▸ tr⟩

end Ssc.TapeCall


