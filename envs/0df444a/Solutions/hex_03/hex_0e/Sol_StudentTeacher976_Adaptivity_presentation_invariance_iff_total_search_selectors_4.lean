-- Prove2me | solution 4 for StudentTeacher976.Adaptivity.presentation_invariance_iff_total_search_selectors
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:57:54.974501+00:00
-- url     : https://prove2.me/submissions/326d3c33-e29a-4668-a058-10fc77e2e848

import Theorems.hex_b0.hex_a3.Thm_StudentTeacher976_Adaptivity_fixed_presentations_with_uniform_resource_gap
import Theorems.hex_dd.hex_41.Thm_StudentTeacher976_Adaptivity_refutation_translation_of_selectors
import Theorems.hex_88.hex_ab.Thm_StudentTeacher976_Adaptivity_uniform_refutation_translation_transfer
import Definitions.hex_c0.hex_ee.Def_StudentTeacher976_Adaptivity_Selectors

set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem solution (i : ℕ) (r q : ℕ → ℕ)
    (hr : AdmissibleRounds r) (hq : AdmissibleQueries q) :
    (∀ (R : SearchRelation) (P Q : RefutablePresentation i R),
      (∃ g : Student, UniformStudent i g ∧ StudentShape Q r q g ∧ StudentWins Q r q g) →
      ∃ f : Student, UniformStudent i f ∧ StudentShape P r q f ∧ StudentWins P r q f) ↔
      SelectorPresentationTranslation.SelectorCollapse i := by
  constructor
  · intro hinvariant R hR htotal b hbound
    by_contra hhard
    obtain ⟨P,Q,hP,_,hQ⟩ := fixed_presentations_with_uniform_resource_gap i R hR htotal b hbound hhard
    exact hP r q hr.1 hq.1 (hinvariant R P Q (hQ r q hr hq))
  · rintro hselectors R P Q ⟨g,hg,hs,hw⟩
    obtain ⟨ψ,heff,hlen,htest⟩ := refutation_translation_of_selectors i hselectors R P Q
    exact uniform_refutation_translation_transfer P Q r q hq.1 ψ heff hlen htest g hg hs hw
