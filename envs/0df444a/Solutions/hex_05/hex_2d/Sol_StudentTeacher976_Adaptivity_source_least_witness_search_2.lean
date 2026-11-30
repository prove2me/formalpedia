-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.source_least_witness_search
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T14:14:42.463102+00:00
-- url     : https://prove2.me/submissions/e7575cc8-3ef7-4518-b99e-ba492f75b673

import Theorems.hex_6a.hex_65.Thm_StudentTeacher976_Adaptivity_least_witness_lexicographic_specification
import Theorems.hex_a7.hex_63.Thm_StudentTeacher976_Adaptivity_next_level_least_witness_search

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.SourceLeastWitnessViaSpec
open QAdvFew.PoQOracle
theorem alignment (i : ℕ) (L : Language) (W : WitnessPresentation i L) :
    ∃ D G : Word → Word,InFP (i+1) D ∧ InFP (i+1) G ∧
      ∀ x,(G x).length=W.length.eval x.length ∧
        ((D x).headD false=true ↔ x∈L) ∧
        leastWitness W x=(if (D x).headD false=true then some (G x) else none) := by
  obtain ⟨D,G,hD,hG,hGs⟩ := next_level_least_witness_search i W.test W.efficient W.length
  refine ⟨D,G,hD,hG,?_⟩
  intro x
  refine ⟨(hGs x).1,(hGs x).2.1.trans (W.represents x).symm,?_⟩
  by_cases hd : (D x).headD false=true
  · rw [if_pos hd]
    apply ((least_witness_lexicographic_specification W x).2 (G x)).mpr
    refine ⟨⟨(hGs x).1,(hGs x).2.2.1 hd⟩,?_⟩
    intro v hv
    exact (hGs x).2.2.2 v hv.1 hv.2
  · rw [if_neg hd]
    apply (least_witness_lexicographic_specification W x).1.mpr
    rintro ⟨v,hv⟩
    exact hd ((hGs x).2.1.mpr ⟨v,hv.1,hv.2⟩)
end StudentTeacher976.Adaptivity.SourceLeastWitnessViaSpec
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (L : Language) (W : WitnessPresentation i L) :
    ∃ D G : Word → Word,InFP (i+1) D ∧ InFP (i+1) G ∧
      ∀ x,(G x).length=W.length.eval x.length ∧
        ((D x).headD false=true ↔ x∈L) ∧
        leastWitness W x=(if (D x).headD false=true then some (G x) else none)  := SourceLeastWitnessViaSpec.alignment i L W
end
