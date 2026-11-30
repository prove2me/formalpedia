-- Prove2me | solution 4 for StudentTeacher976.Adaptivity.normalized_tuple_student_gives_advice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T04:50:22.993237+00:00
-- url     : https://prove2.me/submissions/ede791ce-d908-4827-b6f5-eec2b13168da

import Theorems.hex_28.hex_56.Thm_StudentTeacher976_Adaptivity_positive_tuple_student_gives_advice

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
  apply positive_tuple_student_gives_advice i L W r q hr hq f hf ?_ hpoints
  intro n k hn hk he
  obtain ⟨hshape,hwin⟩ := hstudents n k hn hk he
  refine ⟨hshape,?_⟩
  intro X hX _ H hH
  exact hwin X H hX hH
end
