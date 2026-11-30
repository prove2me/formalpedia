-- Prove2me | solution 5 for StudentTeacher976.Adaptivity.normalized_tuple_student_gives_advice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T05:22:16.85593+00:00
-- url     : https://prove2.me/submissions/1c4f6fb4-ee62-4848-91e3-15fc93614be5

import Theorems.hex_eb.hex_53.Thm_StudentTeacher976_Adaptivity_positive_fixed_teacher_short_traces_give_advice
import Theorems.hex_30.hex_6a.Thm_StudentTeacher976_Adaptivity_fixed_teacher_trace_short

set_option autoImplicit false

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r q : ℕ → ℕ) (hr : AdmissibleRounds r) (hq : AdmissibleQueries q)
    (f : TupleStudent)
    (hf : ∃ F : Word → Word, InFPAdvice i F ∧
      ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
        F (tup [tup X,List.replicate (t+1) true,
          tup (H.map fun B => tup (B.map encodeReply))]) = tup ((f X t H).map tup))
    (hstudents : ∀ n k : ℕ, 0 < n → 0 < k → k = resource r (n*k) →
      TupleStudentShape W n k (resource q (n*k)) f ∧
      TupleStudentWins W n k (resource q (n*k)) (normalize W f))
    (hpoints : ∃ d : ℕ, ∀ n : ℕ, 0 < n → ∃ k : ℕ,
      0 < k ∧ k ≤ (n+1)^d ∧ k = r (n*k)) :
    L ∈ DeltaPoly i := by
  apply positive_fixed_teacher_short_traces_give_advice i L W r q hr hq f hf ?_ hpoints
  intro n k hn hk he
  obtain ⟨hshape,hwin⟩ := hstudents n k hn hk he
  refine ⟨hshape,?_⟩
  intro V hV hVk
  apply fixed_teacher_trace_short W f n k (resource q (n*k)) (V.sort (·≤·)) ?_ hshape hwin
  constructor
  · simpa using hVk
  · intro a ha
    exact (hV a (by simpa using ha)).1
end
