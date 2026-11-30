-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.advice_decision_iff_advised_boolean_function
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T11:34:24.03514+00:00
-- url     : https://prove2.me/submissions/5ba386dc-4545-4668-87f8-4d715093c217

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
import Theorems.hex_e2.hex_49.Thm_StudentTeacher976_Adaptivity_delta_decision_iff_uniform_boolean_function

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdviceDecisionViaUniform
open QAdvFew.PoQOracle
open AdviceComputations (InFPAdvice)

theorem characterization (i : ℕ) (L : Language) :
    L∈DeltaPoly i ↔ ∃ F : Word → Word,InFPAdvice i F ∧
      ∀ x,x∈L ↔ (F x).headD false=true := by
  constructor
  · rintro ⟨O,M,p,b,a,hO,htotal,hb,hL⟩
    let K : Language := {s | M.result O s (p.eval s.length)=some true}
    have hK : K∈Delta i := ⟨O,M,p,hO,htotal,fun _ => Iff.rfl⟩
    obtain ⟨D,hD,hDs⟩ := (delta_decision_iff_uniform_boolean_function i K).mp hK
    refine ⟨fun x => D (tup [x,a x.length]),⟨D,b,a,hD,hb,fun _ => rfl⟩,?_⟩
    intro x
    exact (hL x).trans (hDs (tup [x,a x.length]))
  · rintro ⟨F,⟨G,b,a,hG,hb,hs⟩,hL⟩
    let K : Language := {s | (G s).headD false=true}
    have hK : K∈Delta i :=
      (delta_decision_iff_uniform_boolean_function i K).mpr ⟨G,hG,fun _ => Iff.rfl⟩
    obtain ⟨O,M,p,hO,htotal,hKs⟩ := hK
    refine ⟨O,M,p,b,a,hO,htotal,hb,?_⟩
    intro x
    have h := hKs (tup [x,a x.length])
    change (G (tup [x,a x.length])).headD false=true ↔
      M.result O (tup [x,a x.length]) (p.eval (tup [x,a x.length]).length)=some true at h
    rw [hs x] at h
    exact (hL x).trans h
end StudentTeacher976.Adaptivity.AdviceDecisionViaUniform
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) (L : Language) :
    L∈DeltaPoly i ↔ ∃ f : Word → Word,InFPAdvice i f ∧ ∀ x,x∈L ↔ (f x).headD false=true := AdviceDecisionViaUniform.characterization i L
end
