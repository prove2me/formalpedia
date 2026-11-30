-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.canonical_adaptivity_separation_all_parallel_budgets
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:58:38.321918+00:00
-- url     : https://prove2.me/submissions/36b7cab6-24c5-4e97-bbee-d3887c179730

import Theorems.hex_55.hex_3e.Thm_StudentTeacher976_Adaptivity_canonical_auxiliary_upper_presentation
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
import Theorems.hex_d4.hex_ea.Thm_StudentTeacher976_Adaptivity_sigma_witness_presentation
import Theorems.hex_dc.hex_42.Thm_StudentTeacher976_Adaptivity_auxiliary_test_efficient
import Theorems.hex_3e.hex_9c.Thm_StudentTeacher976_Adaptivity_auxiliary_student_uniform
import Theorems.hex_44.hex_16.Thm_StudentTeacher976_Adaptivity_polynomial_conversion_fixed_points
import Theorems.hex_c1.hex_56.Thm_StudentTeacher976_Adaptivity_canonical_raw_student_to_advised_tuple
import Theorems.hex_2b.hex_4f.Thm_StudentTeacher976_Adaptivity_normalized_tuple_student_gives_advice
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
          StudentShape P r q g ∧ StudentWins P r q g  := by
  classical
  obtain ⟨L,hL,hLhard⟩ : ∃ L : Language,
      L ∈ StudentTeacher976.Adaptivity.Sigma (i+1) ∧ L ∉ DeltaPoly i := by
    simpa only [Set.not_subset] using hardness
  obtain ⟨W⟩ := sigma_witness_presentation i L hL
  obtain ⟨P,htest,href,huniform,hshape,hwin⟩ := canonical_auxiliary_upper_presentation i L W r hr
  refine ⟨auxiliaryRelation W r,P,⟨auxiliaryStudent W r,huniform,hshape,hwin⟩,?_⟩
  intro q hq ⟨g,hg,hshape,hwin⟩
  apply hLhard
  obtain ⟨ε,hε,hbound⟩ := hr.2.2.2
  obtain ⟨f,hf,hstudents⟩ := canonical_raw_student_to_advised_tuple i L W r q P
    htest href g hg hshape hwin
  exact normalized_tuple_student_gives_advice i L W r q hr hq f hf hstudents
    (polynomial_conversion_fixed_points r hr.2.1 ε hε hbound)
