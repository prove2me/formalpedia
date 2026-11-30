-- Prove2me | solution 3 for StudentTeacher976.Adaptivity.delta_boolean_closure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T12:54:34.478517+00:00
-- url     : https://prove2.me/submissions/fb7d8294-36b5-4ad7-b677-13450c75b6c6

import Theorems.hex_f8.hex_99.Thm_StudentTeacher976_Adaptivity_uniform_boolean_truth_table_closure
import Theorems.hex_e2.hex_49.Thm_StudentTeacher976_Adaptivity_delta_decision_iff_uniform_boolean_function

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.UniformBooleanViaTruthTable
open QAdvFew.PoQOracle
theorem closure (i : ℕ) (L K : Language) (hL : L∈Delta i) (hK : K∈Delta i) :
    Lᶜ∈Delta i ∧ (L∩K)∈Delta i ∧ (L∪K)∈Delta i := by
  obtain ⟨F,hF,hFs⟩ := (delta_decision_iff_uniform_boolean_function i L).mp hL
  obtain ⟨G,hG,hGs⟩ := (delta_decision_iff_uniform_boolean_function i K).mp hK
  constructor
  · apply (delta_decision_iff_uniform_boolean_function i _).mpr
    refine ⟨fun x => [!((F x).headD false)],uniform_boolean_truth_table_closure i (fun a _ => !a) F F hF hF,?_⟩
    intro x
    change (¬ (x∈L)) ↔ (!((F x).headD false))=true
    rw [hFs x]
    cases (F x).headD false <;> decide
  · constructor
    · apply (delta_decision_iff_uniform_boolean_function i _).mpr
      refine ⟨fun x => [((F x).headD false && (G x).headD false)],
        uniform_boolean_truth_table_closure i (fun a b => a && b) F G hF hG,?_⟩
      intro x
      change (x∈L ∧ x∈K) ↔ ((F x).headD false && (G x).headD false)=true
      rw [hFs x,hGs x]
      cases (F x).headD false <;> cases (G x).headD false <;> decide
    · apply (delta_decision_iff_uniform_boolean_function i _).mpr
      refine ⟨fun x => [((F x).headD false || (G x).headD false)],
        uniform_boolean_truth_table_closure i (fun a b => a || b) F G hF hG,?_⟩
      intro x
      change (x∈L ∨ x∈K) ↔ ((F x).headD false || (G x).headD false)=true
      rw [hFs x,hGs x]
      cases (F x).headD false <;> cases (G x).headD false <;> decide

end StudentTeacher976.Adaptivity.UniformBooleanViaTruthTable
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (L K : Language) (hL : L∈Delta i) (hK : K∈Delta i) :
    Lᶜ∈Delta i ∧ (L∩K)∈Delta i ∧ (L∪K)∈Delta i := UniformBooleanViaTruthTable.closure i L K hL hK
end
