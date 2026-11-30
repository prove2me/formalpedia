-- Prove2me | solution 3 for StudentTeacher976.Adaptivity.canonical_adaptivity_separation_all_parallel_budgets
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T05:07:03.497232+00:00
-- url     : https://prove2.me/submissions/570caca7-1dc4-4135-b4b4-cd78d43e54f4

import Theorems.hex_55.hex_3e.Thm_StudentTeacher976_Adaptivity_canonical_auxiliary_upper_presentation
import Theorems.hex_d4.hex_ea.Thm_StudentTeacher976_Adaptivity_sigma_witness_presentation
import Theorems.hex_44.hex_16.Thm_StudentTeacher976_Adaptivity_polynomial_conversion_fixed_points
import Theorems.hex_27.hex_07.Thm_StudentTeacher976_Adaptivity_canonical_positive_raw_student_gives_advice

set_option autoImplicit false

section
set_option autoImplicit false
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
  obtain ⟨L,hL,hLhard⟩ : ∃L:Language,L∈StudentTeacher976.Adaptivity.Sigma (i+1) ∧ L∉DeltaPoly i := by
    simpa only [Set.not_subset] using hardness
  obtain ⟨W⟩ := sigma_witness_presentation i L hL
  obtain ⟨P,htest,href,huniform,hshape,hwin⟩ := canonical_auxiliary_upper_presentation i L W r hr
  refine ⟨auxiliaryRelation W r,P,⟨auxiliaryStudent W r,huniform,hshape,hwin⟩,?_⟩
  intro q hq ⟨g,hg,hshape,hwin⟩
  apply hLhard
  obtain ⟨ε,hε,hbound⟩ := hr.2.2.2
  apply canonical_positive_raw_student_gives_advice i L W r q hr hq P htest href g hg hshape ?_
    (polynomial_conversion_fixed_points r hr.2.1 ε hε hbound)
  intro x H _ hH
  exact hwin x H hH
end
