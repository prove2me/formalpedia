-- Prove2me | solution 1 for FoundationsML.MultiClass.multiway_tree_growth_leaf_internal_weight_invariant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:01:30.385355+00:00
-- url     : https://prove2.me/submissions/2f4495d3-e179-4228-a054-fb8f8dd8c396

import Mathlib

theorem solution (w₀ : ℝ) (hw₀ : 0 ≤ w₀) :
    -- a state is `(leaf weights, internal node weights)`; one step expands a leaf of maximal
    -- weight `w` into children with nonnegative weights summing to at most `w`
    let step : Multiset ℝ × Multiset ℝ → Multiset ℝ × Multiset ℝ → Prop := fun S S' =>
      ∃ w L, S.1 = w ::ₘ L ∧ (∀ x ∈ S.1, x ≤ w) ∧
        ∃ cs : Multiset ℝ, (∀ x ∈ cs, 0 ≤ x) ∧ cs.sum ≤ w ∧ S' = (L + cs, w ::ₘ S.2)
    ∀ S, Relation.ReflTransGen step ({w₀}, 0) S → ∀ l ∈ S.1, ∀ m ∈ S.2, l ≤ m := by
  intro step
  let Inv : Multiset ℝ × Multiset ℝ → Prop := fun S =>
    (∀ x ∈ S.1, 0 ≤ x) ∧ ∀ l ∈ S.1, ∀ m ∈ S.2, l ≤ m
  have hinit : Inv ({w₀}, 0) := by
    refine ⟨fun x hx => ?_, fun l _ m hm => ?_⟩
    · rw [Multiset.mem_singleton.1 hx]; exact hw₀
    · simp at hm
  have hstep : ∀ S S', step S S' → Inv S → Inv S' := by
    rintro ⟨A, B⟩ S' ⟨w, L, hA, hmax, cs, hcs0, hcsum, rfl⟩ ⟨h0, hle⟩
    simp only at hA hmax hle h0 ⊢
    have hwA : w ∈ A := hA ▸ Multiset.mem_cons_self _ _
    have hLA : ∀ x ∈ L, x ∈ A := fun x hx => hA ▸ Multiset.mem_cons_of_mem hx
    have hcw : ∀ c ∈ cs, c ≤ w := fun c hc =>
      le_trans (Multiset.single_le_sum hcs0 c hc) hcsum
    refine ⟨fun x hx => ?_, fun l hl m hm => ?_⟩
    · rcases Multiset.mem_add.1 hx with hx | hx
      · exact h0 x (hLA x hx)
      · exact hcs0 x hx
    · rcases Multiset.mem_cons.1 hm with rfl | hm
      · rcases Multiset.mem_add.1 hl with hl | hl
        · exact hmax l (hLA l hl)
        · exact hcw l hl
      · rcases Multiset.mem_add.1 hl with hl | hl
        · exact hle l (hLA l hl) m hm
        · exact le_trans (hcw l hl) (hle w hwA m hm)
  intro S hS
  have : Inv S := by
    induction hS with
    | refl => exact hinit
    | tail _ hst ih => exact hstep _ _ hst ih
  exact this.2
