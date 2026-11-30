-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise722.catEps_mem_eval_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:37:12.726049+00:00
-- url     : https://prove2.me/submissions/44e13812-37ea-4dc2-a8d5-31b291755ebc

import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Mathlib.Computability.EpsilonNFA
import Definitions.hex_97.hex_77.Def_Scott1980_Neighborhood_Exercise722Cat
import Theorems.hex_f4.hex_6d.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inl_some
import Theorems.hex_6f.hex_ef.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inl_none
import Theorems.hex_81.hex_62.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inr_some
import Theorems.hex_57.hex_b3.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inr_none
import Theorems.hex_14.hex_50.Thm_Scott1980_Neighborhood_Exercise722_catEps_start
import Theorems.hex_f6.hex_35.Thm_Scott1980_Neighborhood_Exercise722_catEps_accept
import Theorems.hex_c6.hex_dd.Thm_P2M_Scott1980_Neighborhood_Exercise722_catEps_mem__Closure_iff_a4bfae5bfc55
import Theorems.hex_89.hex_50.Thm_P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
import Theorems.hex_19.hex_76.Thm_Scott1980_Neighborhood_ApproximableMap_comp_rel
import Theorems.hex_74.hex_10.Thm_Scott1980_Neighborhood_ApproximableMap_idMap_rel
import Theorems.hex_3a.hex_38.Thm_Scott1980_Neighborhood_ApproximableMap_iterMap_succ
import Theorems.hex_5f.hex_44.Thm_Scott1980_Neighborhood_ApproximableMap_iterMap_zero
import Theorems.hex_fe.hex_9c.Thm_Scott1980_Neighborhood_ApproximableMap_mem_fixElement
import Theorems.hex_b2.hex_d7.Thm_Scott1980_Neighborhood_ApproximableMap_mem_toElementMap
import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
import Theorems.hex_47.hex_92.Thm_Scott1980_Neighborhood_Exercise722_denote_emptyExpr
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.comp_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.idMap_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.iterMap_succ
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.iterMap_zero
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_fixElement
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_toElementMap
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.toElementMap_idMap
attribute [local simp] Scott1980.Neighborhood.Exercise722.denote_emptyExpr
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal


attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inl_some
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inl_none
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inr_some
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inr_none
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_start
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_accept

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
open Sum Set
variable {σ₁ σ₂ : Type}
variable (M₁ : NFA Bool σ₁) (M₂ : NFA Bool σ₂)
namespace Scott1980.Neighborhood.Exercise722
theorem _root_.solution (x : List Bool) (s : σ₁ ⊕ σ₂) :
    s ∈ (catEps M₁ M₂).eval x ↔
      (∃ s₁, s = inl s₁ ∧ s₁ ∈ M₁.eval x) ∨
      (∃ t, s = inr t ∧ ∃ u v, x = u ++ v ∧ u ∈ M₁.accepts ∧ t ∈ M₂.eval v) := by
  induction x using List.reverseRecOn generalizing s with
  | nil =>
    show s ∈ (catEps M₁ M₂).εClosure (catEps M₁ M₂).start ↔ _
    rw [catEps_start, catEps_mem_εClosure_iff]
    constructor
    · rintro (hs | ⟨⟨q, hq, hqs⟩, hs⟩)
      · obtain ⟨s₁, hs₁, rfl⟩ := hs
        exact Or.inl ⟨s₁, rfl, hs₁⟩
      · obtain ⟨t, ht, rfl⟩ := hs
        refine Or.inr ⟨t, rfl, [], [], rfl, ?_, ht⟩
        obtain ⟨q', hq', hqq⟩ := hqs
        cases hqq
        exact ⟨q, hq, hq'⟩
    · rintro (⟨s₁, rfl, hs₁⟩ | ⟨t, rfl, u, v, hx, hu, hv⟩)
      · exact Or.inl ⟨s₁, hs₁, rfl⟩
      · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hx.symm
        obtain ⟨q, hq, hqstart⟩ := hu
        exact Or.inr ⟨⟨q, hq, q, hqstart, rfl⟩, t, hv, rfl⟩
  | append_singleton x a ih =>
    rw [εNFA.eval_append_singleton, εNFA.mem_stepSet_iff]
    constructor
    · rintro ⟨t, ht, hs⟩
      rw [ih] at ht
      rcases ht with ⟨s₁, rfl, hs₁⟩ | ⟨t₂, rfl, u, v, hx, hu, hv⟩
      · -- came from an `inl` state of `M₁`
        rw [catEps_step_inl_some, catEps_mem_εClosure_iff] at hs
        rcases hs with hs | ⟨⟨q, hq, hqmem⟩, hs⟩
        · -- still in `M₁`: extends the `inl` form
          obtain ⟨s', hs', rfl⟩ := hs
          exact Or.inl ⟨s', rfl, by rw [NFA.eval_append_singleton, NFA.mem_stepSet]; exact ⟨s₁, hs₁, hs'⟩⟩
        · -- `M₁` just reached an accept state on reading `a`: cross to `M₂` (split `v = []`)
          obtain ⟨q', hq', hqq⟩ := hqmem
          cases hqq
          obtain ⟨t', ht', rfl⟩ := hs
          refine Or.inr ⟨t', rfl, x ++ [a], [], (List.append_nil _).symm, ?_, ht'⟩
          rw [NFA.mem_accepts]
          refine ⟨q, hq, ?_⟩
          change q ∈ M₁.eval (x ++ [a])
          rw [NFA.eval_append_singleton, NFA.mem_stepSet]
          exact ⟨s₁, hs₁, hq'⟩
      · -- came from an `inr` state of `M₂`: extends the `inr` form (split `v ↦ v ++ [a]`)
        rw [catEps_step_inr_some, catEps_mem_εClosure_iff] at hs
        rcases hs with hs | ⟨⟨q, _, hqmem⟩, _⟩
        · obtain ⟨t', ht', rfl⟩ := hs
          refine Or.inr ⟨t', rfl, u, v ++ [a], by rw [hx, List.append_assoc], hu, ?_⟩
          rw [NFA.eval_append_singleton, NFA.mem_stepSet]; exact ⟨t₂, hv, ht'⟩
        · exact absurd hqmem (by simp)
    · rintro (⟨s', rfl, hs'⟩ | ⟨t', rfl, u, v, hx, hu, hv⟩)
      · -- `inl` form: step `M₁` one more
        rw [NFA.eval_append_singleton, NFA.mem_stepSet] at hs'
        obtain ⟨s₁, hs₁, hstep⟩ := hs'
        exact ⟨inl s₁, (ih (inl s₁)).mpr (Or.inl ⟨s₁, rfl, hs₁⟩),
          by rw [catEps_step_inl_some, catEps_mem_εClosure_iff]; exact Or.inl ⟨s', hstep, rfl⟩⟩
      · -- `inr` form: the split `x ++ [a] = u ++ v`; cases on whether `v` is empty
        rcases List.eq_nil_or_concat v with rfl | ⟨v', c, rfl⟩
        · -- `v = []`: `u = x ++ [a] ∈ L₁`; cross via the ε-edge after reading `a`
          rw [List.append_nil] at hx; subst hx
          rw [NFA.mem_accepts] at hu
          obtain ⟨q, hq, hqe⟩ := hu
          change q ∈ M₁.eval (x ++ [a]) at hqe
          rw [NFA.eval_append_singleton, NFA.mem_stepSet] at hqe
          obtain ⟨s₁, hs₁, hstep⟩ := hqe
          refine ⟨inl s₁, (ih (inl s₁)).mpr (Or.inl ⟨s₁, rfl, hs₁⟩), ?_⟩
          rw [catEps_step_inl_some, catEps_mem_εClosure_iff]
          exact Or.inr ⟨⟨q, hq, q, hstep, rfl⟩, t', hv, rfl⟩
        · -- `v = v' ++ [c]`: necessarily `c = a`, `x = u ++ v'`; step `M₂` one more
          rw [List.concat_eq_append] at hx hv
          rw [← List.append_assoc] at hx
          obtain ⟨hxe, hac⟩ := List.append_inj' hx rfl
          have hca : c = a := by simpa using hac.symm
          subst hca
          rw [NFA.eval_append_singleton, NFA.mem_stepSet] at hv
          obtain ⟨t₂, ht₂, hstep⟩ := hv
          refine ⟨inr t₂, (ih (inr t₂)).mpr (Or.inr ⟨t₂, rfl, u, v', hxe, hu, ht₂⟩), ?_⟩
          rw [catEps_step_inr_some, catEps_mem_εClosure_iff]
          exact Or.inl ⟨t', hstep, rfl⟩
end Scott1980.Neighborhood.Exercise722
