-- Prove2me | solution 1 for NUS.ForestPivotPlan.exists_maximal_active
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:52:30.223293+00:00
-- url     : https://prove2.me/submissions/f4888f30-969b-499a-9dd5-87b368dc070b

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.ForestPivotPlan
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {st : CompressionState S P C V} {R : ℤ}
namespace NUS.ForestPivotPlan
theorem _root_.solution (plan : ForestPivotPlan st R)
    (hactive : ∃ v, plan.parent v ≠ none) :
    ∃ v y, plan.parent v = some y ∧
      ∀ u z, plan.parent u = some z →
        plan.rank (some u) ≤ plan.rank (some v) := by
  classical
  let A := Finset.univ.filter fun v : V => plan.parent v ≠ none
  have hA : A.Nonempty := by
    obtain ⟨v, hv⟩ := hactive
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  obtain ⟨v, hvA, hvmax⟩ := Finset.exists_max_image A (fun u => plan.rank (some u)) hA
  obtain ⟨y, hy⟩ : ∃ y, plan.parent v = some y := Option.ne_none_iff_exists'.mp
    (Finset.mem_filter.mp hvA).2
  refine ⟨v, y, hy, ?_⟩
  intro u z huz
  apply hvmax
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [huz]; simp⟩
end NUS.ForestPivotPlan
