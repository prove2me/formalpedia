-- Prove2me | solution 1 for PI.EntAtD.W.list_prod_eq_mul_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:10:14.50915+00:00
-- url     : https://prove2.me/submissions/b2278c39-b990-41f4-8708-3683cc52b8a1

import Mathlib
import Definitions.hex_68.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_PMinorAff
import Definitions.hex_86.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_Vanish
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.EntAtD PI.EntAtD.W
open PI.EntAtD
namespace PI.EntAtD.W
theorem _root_.solution {M : Type} [Monoid M] (x : M) :
    ∀ l : List M, (∀ y ∈ l, Commute y x) → x ∈ l → ∃ r : M, l.prod = r * x
  | [], _, hx => absurd hx (List.not_mem_nil)
  | a :: l, hc, hx => by
    rcases List.mem_cons.1 hx with h | h
    · subst h
      refine ⟨l.prod, ?_⟩
      rw [List.prod_cons]
      exact (Commute.list_prod_left _ _ fun y hy => hc y (List.mem_cons_of_mem _ hy)).eq.symm
    · obtain ⟨r, hr⟩ := solution x l (fun y hy => hc y (List.mem_cons_of_mem _ hy)) h
      exact ⟨a * r, by rw [List.prod_cons, hr, mul_assoc]⟩
end PI.EntAtD.W
