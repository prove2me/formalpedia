-- Prove2me | solution 4 for StudentTeacher976.Adaptivity.canonical_adaptivity_separation_all_parallel_budgets
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T05:29:55.308064+00:00
-- url     : https://prove2.me/submissions/1f189aaa-08c6-4855-9bb1-65a246cc2c81

import Theorems.hex_1a.hex_ab.Thm_StudentTeacher976_Adaptivity_unbounded_full_fixed_teacher_executions
import Theorems.hex_55.hex_3e.Thm_StudentTeacher976_Adaptivity_canonical_auxiliary_upper_presentation
import Theorems.hex_c1.hex_56.Thm_StudentTeacher976_Adaptivity_canonical_raw_student_to_advised_tuple
import Theorems.hex_30.hex_6a.Thm_StudentTeacher976_Adaptivity_fixed_teacher_trace_short

set_option autoImplicit false

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ)
    (hardness : ¬ StudentTeacher976.Adaptivity.Sigma (i+1) ⊆ DeltaPoly i)
    (r : ℕ → ℕ) (hr : AdmissibleRounds r) :
    ∃ (R : SearchRelation) (P : RefutablePresentation i R),
      (∃ g : Student, UniformStudent i g ∧
        StudentShape P (fun m => r m+1) (fun _ => 1) g ∧
        StudentWins P (fun m => r m+1) (fun _ => 1) g) ∧
      ∀ q : ℕ → ℕ, AdmissibleQueries q →
        ¬ ∃ g : Student,
          (∃ G : Word → Word, InFPAdvice i G ∧ ∀ x t H,
            G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (g x t H)) ∧
          StudentShape P r q g ∧ StudentWins P r q g := by
  classical
  obtain ⟨L,W,hL,hbad⟩ := unbounded_full_fixed_teacher_executions i hardness r hr
  obtain ⟨P,htest,href,huniform,hshape,hwin⟩ := canonical_auxiliary_upper_presentation i L W r hr
  refine ⟨auxiliaryRelation W r,P,⟨auxiliaryStudent W r,huniform,hshape,hwin⟩,?_⟩
  intro q hq ⟨g,hg,hshape,hwin⟩
  obtain ⟨f,hf,hstudents⟩ := canonical_raw_student_to_advised_tuple i L W r q P htest href g hg hshape hwin
  obtain ⟨n,k,V,hn,hN,hk,heq,hV,hVk,hfull⟩ := hbad q hq f hf
    (fun n k hn hk he => (hstudents n k hn hk he).1) 0
  have he : k=resource r (n*k) := by
    simpa only [resource,Nat.max_eq_right (show 1≤n*k by nlinarith)] using heq
  obtain ⟨hs,hw⟩ := hstudents n k hn hk he
  have hshort := fixed_teacher_trace_short W f n k (resource q (n*k)) (V.sort (·≤·))
    (show TupleShape n k (V.sort (·≤·)) from ⟨by simpa using hVk,fun a ha =>
      (hV a (by simpa using ha)).1⟩) hs hw
  omega
end
