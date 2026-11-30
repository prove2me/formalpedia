-- Prove2me | solution 1 for Scott1982.InfoSys.mem_lamForgetFinset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:13:44.244875+00:00
-- url     : https://prove2.me/submissions/f6867868-19f2-452e-b59a-759095b3b271

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Mathlib.Data.Finset.Card
import Definitions.hex_58.hex_89.Def_Scott1982_Factoid82
import Theorems.hex_70.hex_2d.Thm_Scott1982_Constructive_mem_funion
attribute [local simp] Scott1982.Constructive.mem_funion



set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution {u : Finset (LamToken A)} {t : RawLamToken α} :
    t ∈ lamForgetFinset A u ↔ ∃ p ∈ u, p.val = t := by
  have aux (s : Multiset (LamToken A)) :
      t ∈ Multiset.foldr (lamForgetInsert (A := A)) ∅ s ↔ ∃ p ∈ s, p.val = t := by
    refine Multiset.induction_on s ?_ ?_
    · constructor
      · intro ht; exact False.elim (Finset.notMem_empty t ht)
      · rintro ⟨_, hp, _⟩; exact False.elim (by cases hp)
    · intro p rest ih
      simp only [Multiset.foldr_cons, lamForgetInsert, Finset.mem_insert, ih, Multiset.mem_cons]
      constructor
      · rintro (rfl | ⟨q, hq, hq'⟩)
        · exact ⟨p, Or.inl rfl, rfl⟩
        · exact ⟨q, Or.inr hq, hq'⟩
      · rintro ⟨q, hq, hq'⟩
        rcases hq with rfl | hq
        · exact Or.inl hq'.symm
        · exact Or.inr ⟨q, hq, hq'⟩
  simpa [lamForgetFinset] using aux u.1
end Scott1982.InfoSys
