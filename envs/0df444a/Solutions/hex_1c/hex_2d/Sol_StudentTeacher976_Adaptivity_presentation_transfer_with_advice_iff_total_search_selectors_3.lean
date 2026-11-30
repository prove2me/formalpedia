-- Prove2me | solution 3 for StudentTeacher976.Adaptivity.presentation_transfer_with_advice_iff_total_search_selectors
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:41:06.746002+00:00
-- url     : https://prove2.me/submissions/6c703e2b-392d-4dbc-969e-b26402b67c24

import Theorems.hex_bd.hex_37.Thm_StudentTeacher976_Adaptivity_fixed_presentations_with_advice_hardness
import Theorems.hex_5c.hex_c4.Thm_StudentTeacher976_Adaptivity_advice_refutation_translation_iff_selectors
import Theorems.hex_d5.hex_ac.Thm_StudentTeacher976_Adaptivity_advice_refutation_translation_transfer
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem solution (i : ℕ) (r q : ℕ → ℕ)
    (hr : AdmissibleRounds r) (hq : AdmissibleQueries q) :
    (∀ (R : SearchRelation) (P Q : RefutablePresentation i R),
      (∃ g : Student,UniformStudent i g ∧ StudentShape Q r q g ∧ StudentWins Q r q g) →
      ∃ f : Student,
        (∃ F : Word → Word,InFPAdvice i F ∧ ∀ (x : Word) (t : ℕ) (H : List (List Word)),
          F (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H)) ∧
        StudentShape P r q f ∧ StudentWins P r q f) ↔
      AdviceSelectorTranslation.SelectorCollapse i := by
  constructor
  · intro hinvariant R hR htotal b hbound
    by_contra hhard
    obtain ⟨P,Q,hP,_,hQ⟩ :=
      fixed_presentations_with_advice_hardness i R hR htotal b hbound hhard
    exact hP r q hr.1 hq.1 (hinvariant R P Q (hQ r q hr hq))
  · rintro hselectors R P Q ⟨g,hg,hs,hw⟩
    obtain ⟨ψ,heff,hlen,htest⟩ :=
      (advice_refutation_translation_iff_selectors i).mpr hselectors R P Q
    exact advice_refutation_translation_transfer P Q r q hq.1 ψ heff hlen htest g hg hs hw
