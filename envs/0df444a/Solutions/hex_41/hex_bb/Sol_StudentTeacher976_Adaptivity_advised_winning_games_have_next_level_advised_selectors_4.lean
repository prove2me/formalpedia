-- Prove2me | solution 4 for StudentTeacher976.Adaptivity.advised_winning_games_have_next_level_advised_selectors
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T14:57:16.108736+00:00
-- url     : https://prove2.me/submissions/330d37c4-aab6-429b-b4b9-6a327ea4a2b6

import Theorems.hex_47.hex_94.Thm_StudentTeacher976_Adaptivity_advised_student_full_shape_normalization
import Theorems.hex_79.hex_01.Thm_StudentTeacher976_Adaptivity_advised_games_on_promised_domains_have_next_level_selectors

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdvisedGameUpperViaFullShape
open QAdvFew.PoQOracle
open AdviceComputations (InFPAdvice)
theorem selector (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q) (f : Student)
    (hf : ∃ G : Word→Word,InFPAdvice i G ∧ ∀ x t H,
      G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H))
    (hshape : StudentShape P r q f) (hwin : StudentWins P r q f) :
    ∃ S : Word→Word,InFPAdvice (i+1) S ∧ ∀ x,R x (S x) := by
  obtain ⟨g,hg,hgshape,hagree,hwinning⟩ := advised_student_full_shape_normalization i P r q hr hq f hf
  have hgwin : StudentWins P r q g := hwinning.mpr hwin
  obtain ⟨S,hS,hSs⟩ := advised_games_on_promised_domains_have_next_level_selectors i P r q hr hq Set.univ g hg
    (fun x hx t H ht hH => (hgshape.1.choose_spec x t H ht hH).1)
    (fun x hx K hK => hgwin x K hK)
  exact ⟨S,hS,fun x => hSs x (Set.mem_univ x)⟩
end StudentTeacher976.Adaptivity.AdvisedGameUpperViaFullShape
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q) (f : Student)
    (hf : ∃ G : Word→Word,InFPAdvice i G ∧ ∀ x t H,
      G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H))
    (hshape : StudentShape P r q f) (hwin : StudentWins P r q f) :
    ∃ S : Word→Word,InFPAdvice (i+1) S ∧ ∀ x,R x (S x) := AdvisedGameUpperViaFullShape.selector i P r q hr hq f hf hshape hwin
end
