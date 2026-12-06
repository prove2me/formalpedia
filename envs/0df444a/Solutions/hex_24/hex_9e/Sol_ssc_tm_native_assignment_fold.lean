-- Prove2me | solution 1 for ssc_tm_native_assignment_fold
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:59.994105+00:00
-- url     : https://prove2.me/submissions/5057e9b7-2612-4864-86ce-c1e01a148820

import Definitions.hex_42.hex_09.Def_SscWorkflowAssignment

open Ssc Ssc.StackCode Ssc.StackCode.Workflow Ssc.WordCode Ssc.WordCode.Resources
open OAI.Algorithms.SubexponentialSAT

/-- Exhaustive binary iteration with a separately bounded machine call at each assignment.
The bound for the callee's number of transitions is independent of its tape-space bound. -/
theorem solution {v : ℕ} (e : WordVisit.Slots v) (body : Routine (v+3)) :
    ∃ d : ℕ, ∀ (w B S H : ℕ) (I : ℕ→Store v→Prop) (s : Store v),
    let increment := Assignment.advance e
    let peak := max S ((v+3)*(B+1)+B^d+1)
    2≤B → I 0 s → (s (e 0)).length=w → bitsValue (s (e 0))=0 →
    (∀ j a, j<2^w → I j a → (a (e 0)).length=w → bitsValue (a (e 0))=j →
      ∃ (t : ℕ) (b : Store v), t≤H ∧ body.Returns S (ListRegisterProgram.wordStore a) t (ListRegisterProgram.wordStore b) ∧
        b (e 0)=a (e 0) ∧ Fits b B ∧ I (j+1) (increment.proc.result b)) →
    ∃ (t : ℕ) (out : Store v), t≤(H+B^d+3)*2^w ∧
      (Assignment.routine e body).Returns peak (ListRegisterProgram.wordStore s) t (ListRegisterProgram.wordStore out) ∧
      I (2^w) out ∧ out (e 3)=[] ∧ bitsValue (out (e 0))=0 := by
  obtain ⟨d,price⟩ := Assignment.cost e
  refine ⟨d,?_⟩
  intro w B S H I s
  dsimp only
  intro enough init len zero work
  let P := Assignment.parts e body
  let R := Assignment.go e
  let K := max S ((v+3)*(B+1)+B^d+1)
  let L := H+B^d+3
  let advance := Assignment.advance e
  have walk (remaining j : ℕ) (eq : j+(remaining+1)=2^w) (a : Store v) (inv : I j a)
      (wlen : (a (e 0)).length=w) (rank : bitsValue (a (e 0))=j) :
      ∃ (u : ℕ) (out : Store v), u≤L*(remaining+1) ∧
        Execution P R K false (ListRegisterProgram.wordStore a) u (ListRegisterProgram.wordStore out) ∧
        I (2^w) out ∧ out (e 3)=[] ∧ bitsValue (out (e 0))=0 := by
    induction remaining generalizing a j with
    | zero =>
      have last : j+1=2^w := by omega
      obtain ⟨t,b,ht,body_,kept,fit,after_⟩ := work j a (by omega) inv wlen rank
      have first_ := widen body body_ (le_max_left S ((v+3)*(B+1)+B^d+1))
      let out := advance.proc.result b
      have next := (Assignment.nextWord e b).2
      rw [kept,wlen,rank,if_pos last] at next
      have budget := price B b enough fit
      obtain ⟨n,hn,counter⟩ := wordReturns advance.proc b (B:=K)
        (by have h := packedSize b fit; exact (by change _≤max _ _; apply le_trans _ (le_max_right _ _); dsimp only [advance] at *; omega))
      have go : (R true).select (ListRegisterProgram.wordStore out)=none := Assignment.exits e out next.1
      refine ⟨t+1+(n+1),out,?_,.next first_ rfl (.finish counter go),last ▸ after_,next⟩
      dsimp only [advance] at hn; simp only [Nat.zero_add,Nat.mul_one]; dsimp only [L]; omega
    | succ remaining ih =>
      obtain ⟨t,b,ht,body_,kept,fit,after_⟩ := work j a (by omega) inv wlen rank
      have first_ := widen body body_ (le_max_left S ((v+3)*(B+1)+B^d+1))
      let mid := advance.proc.result b
      obtain ⟨same,next⟩ := Assignment.nextWord e b
      rw [kept,wlen] at same
      rw [kept,wlen,rank,if_neg (by omega)] at next
      have budget := price B b enough fit
      obtain ⟨n,hn,counter⟩ := wordReturns advance.proc b (B:=K)
        (by have h := packedSize b fit; exact (by change _≤max _ _; apply le_trans _ (le_max_right _ _); dsimp only [advance] at *; omega))
      obtain ⟨u,out,hu,r,post,_stop,reset⟩ := ih (j+1) (by omega) mid after_ same next.2
      have go : (R true).select (ListRegisterProgram.wordStore mid)=some false := Assignment.again e mid next.1
      refine ⟨t+1+(n+1+u),out,?_,.next first_ rfl (.next counter go r),post,_stop,reset⟩
      rw [Nat.mul_succ]; dsimp only [advance] at hn; dsimp only [L] at *; omega
  have pos := Nat.two_pow_pos w
  obtain ⟨r,sz⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  obtain ⟨t,out,ht,exec,post,done_,reset⟩ := walk r 0 (by omega) s init len zero
  exact ⟨t,out,by simpa only [sz] using ht,linkedReturns exec,post,done_,reset⟩
