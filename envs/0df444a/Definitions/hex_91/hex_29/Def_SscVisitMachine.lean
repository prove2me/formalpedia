-- Prove2me | Definitions.hex_91.hex_29.Def_SscVisitMachine
-- name    : SscVisitMachine
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:32.046006+00:00
-- url     : https://prove2.me/theorems/91296b58-4951-559b-a380-6b7e4d2fc927
-- title:
--   Initialization, assignment visits and final output
-- statement:
--   A single finite controller initializes the register bank, invokes a callback and a fixed-width counter, then runs the final decoding routine.

import Definitions.hex_1f.hex_a4.Def_SscWorkflowRoutines

namespace Ssc.WordCode.VisitMachine

open StackCode StackCode.Workflow OAI.Algorithms.SubexponentialSAT

inductive Phase where | start | visit | finish deriving DecidableEq

instance : Fintype Phase := ⟨{.start,.visit,.finish},by intro i; cases i <;> simp⟩

def parts {v} (init body finish : Proc v) : Phase→Routine (v+3)
  | .start => Workflow.word init
  | .visit => Workflow.word body
  | .finish => Workflow.word finish

def route {v} (test : Fin v) : Phase→Route (v+3) Phase
  | .start => .go (some .visit)
  | .visit => .test (ListRegisterProgram.port test) (some .finish) (some .visit) (some .visit)
  | .finish => .go none

theorem enters {v} (test : Fin v) (s : Store v) :
    ((route test .visit).select (ListRegisterProgram.wordStore s))=
      if (s test).isEmpty then some .finish else some .visit := by
  simp only [route,Route.select,ListRegisterProgram.wordStore_port]
  cases h : s test with
  | nil => rfl
  | cons b bs => cases b <;> rfl

abbrev peak (v B H : ℕ) := (v+3)*(B+1)+H+1

private theorem returns {v B H} (p : Proc v) (s : Store v) (fit : Resources.Fits s B) (cost : p.bound s≤H) :
    ∃ t≤H+1, (Workflow.word p).Returns (peak v B H) (ListRegisterProgram.wordStore s) t
        (ListRegisterProgram.wordStore (p.result s)) := by
  have size := packedSize s fit
  obtain ⟨t,time,exec⟩ := wordReturns p s (B:=peak v B H) (by dsimp only [peak]; omega)
  exact ⟨t,by omega,exec⟩

private theorem visits {v B H count} (init body finish : Proc v) (test : Fin v) {s out : Store v}
    (calls : Rounds body test B H s count out)
    (post : ∃ u≤H+2, Execution (parts init body finish) (route test) (peak v B H) .finish
      (ListRegisterProgram.wordStore out) u (ListRegisterProgram.wordStore (finish.result out))) :
    ∃ u≤(H+2)*(count+1), Execution (parts init body finish) (route test) (peak v B H) .visit
      (ListRegisterProgram.wordStore s) u (ListRegisterProgram.wordStore (finish.result out)) := by
  induction calls with
  | @finish a fit time end_ =>
    obtain ⟨u,hu,post'⟩ := post
    obtain ⟨t,ht,call⟩ := returns body a fit time
    have go : ((route test) .visit).select (ListRegisterProgram.wordStore (body.result a))=some .finish := by
      rw [enters,end_]; rfl
    exact ⟨t+1+u,by omega,.next call go post'⟩
  | @more a n z fit time next_ more ih =>
    obtain ⟨u,hu,tail⟩ := ih post
    obtain ⟨t,ht,call⟩ := returns body a fit time
    have go : ((route test) .visit).select (ListRegisterProgram.wordStore (body.result a))=some .visit := by
      rw [enters]; simp [next_]
    exact ⟨t+1+u,by rw [Nat.mul_succ]; omega,.next call go tail⟩

theorem execute {v B H count} (init body finish : Proc v) (test : Fin v) (s : Store v) {out : Store v}
    (input : Resources.Fits s B) (initTime : init.bound s≤H) (rounds : Rounds body test B H (init.result s) count out)
    (finalSize : Resources.Fits out B) (finalTime : finish.bound out≤H) :
    ∃ T≤(H+2)*(count+2), Execution (parts init body finish) (route test) (peak v B H) .start
      (ListRegisterProgram.wordStore s) T (ListRegisterProgram.wordStore (finish.result out)) := by
  let P := parts init body finish
  let R := route test
  let K := peak v B H
  have post : ∃ u≤H+2, Execution P R K .finish (ListRegisterProgram.wordStore out) u
        (ListRegisterProgram.wordStore (finish.result out)) := by
    obtain ⟨t,ht,call⟩ := returns finish out finalSize finalTime
    exact ⟨t+1,by omega,.finish call rfl⟩
  obtain ⟨u,hu,tail⟩ := visits init body finish test rounds post
  obtain ⟨t,ht,first⟩ := returns init s input initTime
  exact ⟨t+1+u,by rw [show count+2=(count+1)+1 by omega,Nat.mul_succ]; omega,.next first rfl tail⟩

end Ssc.WordCode.VisitMachine


