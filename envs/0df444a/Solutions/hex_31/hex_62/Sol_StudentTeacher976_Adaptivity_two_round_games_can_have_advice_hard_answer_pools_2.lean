-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.two_round_games_can_have_advice_hard_answer_pools
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T13:30:16.671274+00:00
-- url     : https://prove2.me/submissions/3c338dd1-d081-4b30-a5bf-03a771e38ad6

import Theorems.hex_34.hex_c2.Thm_StudentTeacher976_Adaptivity_two_round_games_force_superpolynomial_answer_pool_failures

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AnswerPoolHardnessViaFailureCounts
open QAdvFew.PoQOracle
open AdviceComputations (InFPAdvice)
theorem obstruction (i : ℕ) (hardness : ¬StudentTeacher976.Adaptivity.Sigma (i+1)⊆DeltaPoly i) :
    ∃ R : SearchRelation,R∈ST i (fun _ => 2) (fun _ => 1) ∧
      {s | ∃ x y,s=tup [x,y] ∧ R x y}∉DeltaPoly i ∧
      ¬∃ B : Word→List Word,InFPAdvice i (fun x => tup (B x)) ∧
        ∀ x,∃ y∈B x,R x y := by
  classical
  obtain ⟨R,hupper,hgraph,hfail⟩ := two_round_games_force_superpolynomial_answer_pool_failures i hardness
  refine ⟨R,hupper,hgraph,?_⟩
  rintro ⟨B,hB,hcover⟩
  obtain ⟨n,V,hn,hN,hbad,hcard⟩ := hfail B hB 0 0
  have hpos : 0<V.card := by simpa using hcard
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hpos
  obtain ⟨y,hy,hR⟩ := hcover x
  exact (hbad x hx).2 y hy hR
end StudentTeacher976.Adaptivity.AnswerPoolHardnessViaFailureCounts
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) (hardness : ¬StudentTeacher976.Adaptivity.Sigma (i+1)⊆DeltaPoly i) :
    ∃ R : SearchRelation,R∈ST i (fun _ => 2) (fun _ => 1) ∧
      {s | ∃ x y,s=tup [x,y] ∧ R x y}∉DeltaPoly i ∧
      ¬∃ B : Word→List Word,InFPAdvice i (fun x => tup (B x)) ∧
        ∀ x,∃ y∈B x,R x y := AnswerPoolHardnessViaFailureCounts.obstruction i hardness
end
