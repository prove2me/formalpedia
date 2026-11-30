-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.eventual_short_traces_outside_polynomial_exceptions_give_advice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T05:40:34.995928+00:00
-- url     : https://prove2.me/submissions/8067791e-1d8e-42aa-bb8a-7b6eeb86f8db

import Theorems.hex_61.hex_65.Thm_StudentTeacher976_Adaptivity_selected_positive_short_traces_give_advice

set_option autoImplicit false

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r q : ℕ → ℕ) (hr : AdmissibleRounds r) (hq : AdmissibleQueries q)
    (N : ℕ) (B : ℕ→List Word) (p : Polynomial ℕ)
    (hB : ∀n,(B n).length≤p.eval n) (f : TupleStudent)
    (hf : ∃ F : Word → Word, InFPAdvice i F ∧
      ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
        F (tup [tup X,List.replicate (t+1) true,
          tup (H.map fun B => tup (B.map encodeReply))]) = tup ((f X t H).map tup))
    (hstudents : ∀ n k : ℕ,0<n → N≤n → 0<k → k=resource r (n*k) →
      TupleStudentShape W n k (resource q (n*k)) f ∧
      (∀V : Finset Word,(∀a∈V,a∈positiveInputs W n ∧ a∉B n) → V.card=k →
        (fixedTrace W f (resource q (n*k)) (V.sort (·≤·)) k).length<k))
    (hpoints : ∃ d : ℕ, ∀ n : ℕ, 0 < n → N≤n → ∃ k : ℕ,
      0 < k ∧ k ≤ (n+1)^d ∧ k = r (n*k)) :
    L ∈ DeltaPoly i := by
  apply selected_positive_short_traces_give_advice i L W r q hr hq N B p hB f hf ?_
  obtain ⟨d,hd⟩ := hpoints
  refine ⟨d,?_⟩
  intro n hn hN
  obtain ⟨k,hk,hkd,he⟩ := hd n hn hN
  have her : k=resource r (n*k) := by
    simpa only [resource,Nat.max_eq_right (show 1≤n*k by nlinarith)] using he
  obtain ⟨hs,ht⟩ := hstudents n k hn hN hk her
  exact ⟨k,hk,hkd,he,hs,ht⟩
end
