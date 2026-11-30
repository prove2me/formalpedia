-- Prove2me | solution 1 for PvsNP.large_nonconflicting_classes
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T19:56:06.239921+00:00
-- url     : https://prove2.me/submissions/04b5c21f-82da-49f1-af4b-40776adaecf9

import Mathlib

set_option autoImplicit false

theorem solution {V Tag : Type*} [DecidableEq Tag]
    (population : Finset V) (classes : Finset Tag) (classify : V → Tag)
    (conflict : Tag → Tag → Prop) [DecidableRel conflict] (threshold bound : ℕ)
    (inClasses : ∀ v ∈ population, classify v ∈ classes)
    (limited : ∀ v ∈ population,
      (population.filter (fun w => conflict (classify v) (classify w))).card ≤ bound)
    (space : classes.card * threshold + bound < population.card) :
    ∃ v ∈ population, ∃ w ∈ population,
      ¬conflict (classify v) (classify w) ∧
      threshold ≤ (population.filter (fun x => classify x = classify v)).card ∧
      threshold ≤ (population.filter (fun x => classify x = classify w)).card := by
  classical
  let fiber (a : Tag) := population.filter (fun v => classify v = a)
  let smallTypes := classes.filter (fun a => (fiber a).card < threshold)
  let small := smallTypes.biUnion fiber
  have smallBound : small.card ≤ classes.card * threshold := by
    have group := Finset.card_biUnion_le_card_mul smallTypes fiber threshold
      (fun a ha => (Finset.mem_filter.mp ha).2.le)
    exact group.trans (Nat.mul_le_mul_right _ (Finset.card_filter_le _ _))
  have large (v : V) (present : v ∈ population) (outside : v ∉ small) :
      threshold ≤ (fiber (classify v)).card := by
    by_contra! short
    exact outside (Finset.mem_biUnion.mpr ⟨classify v,
      Finset.mem_filter.mpr ⟨inClasses v present, short⟩, Finset.mem_filter.mpr ⟨present, rfl⟩⟩)
  have someLarge : small.card < population.card := by omega
  obtain ⟨v, hv, vLarge⟩ := Finset.exists_mem_notMem_of_card_lt_card someLarge
  let conflicts := population.filter (fun w => conflict (classify v) (classify w))
  have excluded : (small ∪ conflicts).card < population.card := calc
    _ ≤ small.card + conflicts.card := Finset.card_union_le _ _
    _ ≤ classes.card * threshold + bound := Nat.add_le_add smallBound (limited v hv)
    _ < population.card := space
  obtain ⟨w, hw, outside⟩ := Finset.exists_mem_notMem_of_card_lt_card excluded
  have wLarge : w ∉ small := fun member => outside (Finset.mem_union_left _ member)
  have noConflict : ¬conflict (classify v) (classify w) :=
    fun h => outside (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, h⟩))
  exact ⟨v, hv, w, hw, noConflict, large v hv vLarge, large w hw wLarge⟩

#print axioms solution
