-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.input_reachable_oracle_advice_simulation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T01:54:29.31741+00:00
-- url     : https://prove2.me/submissions/7fe9a8b2-1b70-4468-afc7-0f9db08a0ba2

import Theorems.hex_59.hex_81.Thm_StudentTeacher976_Adaptivity_polynomial_exception_oracle_advice_simulation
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
  apply polynomial_exception_oracle_advice_simulation i F hF O M p A (fun _ => []) 0 0
  · intro n
    simp
  · intro n q hq
    cases hq
  · intro x hx t ht
    dsimp only
    intro hstate
    exact Or.inl (hqueries x hx t ht hstate)
