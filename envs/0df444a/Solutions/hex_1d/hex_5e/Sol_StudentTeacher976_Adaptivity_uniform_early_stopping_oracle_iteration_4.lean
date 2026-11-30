-- Prove2me | solution 4 for StudentTeacher976.Adaptivity.uniform_early_stopping_oracle_iteration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T13:42:32.083283+00:00
-- url     : https://prove2.me/submissions/59ef30f3-c9de-41be-80ff-e51ab6113019

import Theorems.hex_f8.hex_87.Thm_StudentTeacher976_Adaptivity_uniform_early_stopping_oracle_iteration_on_domain

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.GlobalUniformStopFromDomain
open QAdvFew.PoQOracle Turing.MultiTapeTM
theorem uniform (i : ℕ) (F C : Word → Word) (hF : InFP i F) (hC : InFP i C)
    (prep : Word → ℕ × Word)
    (hp : ComputableTidilyInPolyTime prep encBits (encPair encUnary encBits))
    (B : Polynomial ℕ)
    (horbit : ∀ x : Word,∀ j≤(prep x).1,(F^[j] (prep x).2).length≤B.eval x.length) :
    let S : Word → Word := fun s => if (C s).headD false then s else F s
    InFP i (fun x => S^[(prep x).1] (prep x).2) ∧
      ∀ x : Word, ∃ j≤(prep x).1,
        S^[(prep x).1] (prep x).2 = F^[j] (prep x).2 ∧
        (j=(prep x).1 ∨ (C (F^[j] (prep x).2)).headD false=true) ∧
        ∀ k<j,(C (F^[k] (prep x).2)).headD false=false := by
  let S := fun s : Word => if (C s).headD false then s else F s
  obtain ⟨G,hG,hSpec⟩ := uniform_early_stopping_oracle_iteration_on_domain i F C hF hC
    prep hp B Set.univ (fun x _ j hj => horbit x j hj)
  have hEq : G=(fun x => S^[(prep x).1] (prep x).2) := by
    funext x
    exact (hSpec x (Set.mem_univ x)).1
  refine ⟨hEq ▸ hG,?_⟩
  intro x
  obtain ⟨j,hj,hvalue,hterm,hpre⟩ := (hSpec x (Set.mem_univ x)).2
  exact ⟨j,hj,((hSpec x (Set.mem_univ x)).1).symm.trans hvalue,hterm,hpre⟩
end StudentTeacher976.Adaptivity.GlobalUniformStopFromDomain
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity Turing.MultiTapeTM
theorem solution (i : ℕ) (F C : Word → Word) (hF : InFP i F) (hC : InFP i C)
    (prep : Word → ℕ × Word)
    (hp : ComputableTidilyInPolyTime prep encBits (encPair encUnary encBits))
    (B : Polynomial ℕ)
    (horbit : ∀ x : Word,∀ j≤(prep x).1,(F^[j] (prep x).2).length≤B.eval x.length) :
    let S : Word → Word := fun s => if (C s).headD false then s else F s
    InFP i (fun x => S^[(prep x).1] (prep x).2) ∧
      ∀ x : Word, ∃ j≤(prep x).1,
        S^[(prep x).1] (prep x).2 = F^[j] (prep x).2 ∧
        (j=(prep x).1 ∨ (C (F^[j] (prep x).2)).headD false=true) ∧
        ∀ k<j,(C (F^[k] (prep x).2)).headD false=false := GlobalUniformStopFromDomain.uniform i F C hF hC prep hp B horbit
end
