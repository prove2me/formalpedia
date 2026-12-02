-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.advised_winning_games_have_next_level_advised_selectors
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T14:31:18.677189+00:00
-- url     : https://prove2.me/submissions/8c798718-ae3e-4669-8bb6-5c58823b00e7

import Theorems.hex_79.hex_01.Thm_StudentTeacher976_Adaptivity_advised_games_on_promised_domains_have_next_level_selectors

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdvisedGameUpperViaDomains
open QAdvFew.PoQOracle
open AdviceComputations (InFPAdvice)
theorem selector (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q) (f : Student)
    (hf : ∃ G : Word→Word,InFPAdvice i G ∧ ∀ x t H,
      G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H))
    (hshape : StudentShape P r q f) (hwin : StudentWins P r q f) :
    ∃ S : Word→Word,InFPAdvice (i+1) S ∧ ∀ x,R x (S x) := by
  obtain ⟨S,hS,hSs⟩ := advised_games_on_promised_domains_have_next_level_selectors i P r q hr hq Set.univ f hf
    (fun x hx t H ht hH => (hshape.1.choose_spec x t H ht hH).1)
    (fun x hx K hK => hwin x K hK)
  exact ⟨S,hS,fun x => hSs x (Set.mem_univ x)⟩
end StudentTeacher976.Adaptivity.AdvisedGameUpperViaDomains
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q) (f : Student)
    (hf : ∃ G : Word→Word,InFPAdvice i G ∧ ∀ x t H,
      G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H))
    (hshape : StudentShape P r q f) (hwin : StudentWins P r q f) :
    ∃ S : Word→Word,InFPAdvice (i+1) S ∧ ∀ x,R x (S x) := AdvisedGameUpperViaDomains.selector i P r q hr hq f hf hshape hwin
end
