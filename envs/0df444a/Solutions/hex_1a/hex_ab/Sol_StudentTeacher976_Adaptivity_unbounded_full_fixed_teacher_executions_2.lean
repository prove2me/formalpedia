-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.unbounded_full_fixed_teacher_executions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T05:37:33.337921+00:00
-- url     : https://prove2.me/submissions/82c419e6-44b9-4087-a7cd-e9cdb5e45295

import Theorems.hex_b3.hex_6d.Thm_StudentTeacher976_Adaptivity_unbounded_full_fixed_teacher_executions_outside_polynomial_exceptions

set_option autoImplicit false

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ)
    (hardness : ¬StudentTeacher976.Adaptivity.Sigma (i+1)⊆DeltaPoly i)
    (r : ℕ→ℕ) (hr : AdmissibleRounds r) :
    ∃(L : Language)(W : WitnessPresentation i L),L∈StudentTeacher976.Adaptivity.Sigma (i+1) ∧
      ∀(q : ℕ→ℕ),AdmissibleQueries q → ∀(f : TupleStudent),
      (∃F : Word→Word,InFPAdvice i F ∧
        ∀(X : List Word)(t : ℕ)(H : List (List TupleReply)),
          F (tup [tup X,List.replicate (t+1) true,
            tup (H.map fun B=>tup (B.map encodeReply))])=tup ((f X t H).map tup)) →
      (∀n k : ℕ,0<n → 0<k → k=resource r (n*k) →
        TupleStudentShape W n k (resource q (n*k)) f) →
      ∀N : ℕ,∃(n k : ℕ)(V : Finset Word),
        0<n ∧ N≤n ∧ 0<k ∧ k=r (n*k) ∧
        (∀a∈V,a∈positiveInputs W n) ∧ V.card=k ∧
        (fixedTrace W f (resource q (n*k)) (V.sort (·≤·)) k).length=k := by
  obtain ⟨L,W,hL,hbad⟩ := unbounded_full_fixed_teacher_executions_outside_polynomial_exceptions i hardness r hr
  refine ⟨L,W,hL,?_⟩
  intro q hq f hf hs N
  obtain ⟨n,k,V,hn,hN,hk,he,hV,hVk,hfull⟩ := hbad q hq f hf hs (fun _=>[]) 0 (by simp) N
  exact ⟨n,k,V,hn,hN,hk,he,fun a ha => (hV a ha).1,hVk,hfull⟩
end
