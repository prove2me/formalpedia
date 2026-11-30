-- Prove2me | solution 3 for StudentTeacher976.Adaptivity.input_reachable_oracle_advice_simulation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T02:07:02.568999+00:00
-- url     : https://prove2.me/submissions/0ae1a93c-71c2-4ba5-a2cc-b116decda49d

import Theorems.hex_f3.hex_15.Thm_StudentTeacher976_Adaptivity_polynomial_exception_count_advice_simulation
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) (O : Oracle) (F : Word → Word) (hF : InFPAdvice i F)
    (M : OTM) (p : Polynomial ℕ) (A : Set Word)
    (hqueries : ∀ (x : Word),x∈A → ∀ (t : ℕ),t < p.eval x.length →
      let c := M.runCfg O x t
      c.state=3 → (F (tup [x,OTM.readBits c.query c.qhi])).headD false=O (OTM.readBits c.query c.qhi)) :
    ∃ D G : Word → Word,InFPAdvice i D ∧ InFPAdvice i G ∧
      ∀ x,x∈A → D x=[(M.result O x (p.eval x.length)).getD false] ∧
        G x=M.output O x (p.eval x.length) := by
  apply polynomial_exception_count_advice_simulation i F hF O M p A (fun _ => []) 0
  · intro n
    simp
  · intro x hx t ht
    dsimp only
    intro hstate
    exact Or.inl (hqueries x hx t ht hstate)
