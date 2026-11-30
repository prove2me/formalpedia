-- Prove2me | solution 1 for PaperI.Split.residual_duality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:56:39.731021+00:00
-- url     : https://prove2.me/submissions/cc6cc4ee-4540-4912-ae00-43ba4f8f64f9

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_d4.hex_79.Thm_ErdosPaperI_FiniteLP_covering_packing_duality
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
attribute [local simp] ErdosPaperI.FiniteLP.toE_apply



set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)
namespace PaperI.Split
theorem _root_.solution :
    ∃ w2 : CliqueTri G → ℝ, ResidualPacking G w2 ∧ (∑ t, w2 t) = G.Mr := by
  classical
  -- incidence matrix of the clique-edge / clique-triangle system
  set A : CliqueEdge G → CliqueTri G → ℝ :=
    fun e t => if edgeMem G (Sum.inl e) (Sum.inl t) then (1 : ℝ) else 0 with hA_def
  -- rewriting a full sum against `A` as a sum over the incident indices
  have hrow_t : ∀ (e : CliqueEdge G) (w : CliqueTri G → ℝ),
      ∑ t ∈ Finset.univ.filter (fun t => edgeMem G (Sum.inl e) (Sum.inl t)), w t
        = ∑ t, A e t * w t := by
    intro e w
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : edgeMem G (Sum.inl e) (Sum.inl t) <;> simp [hA_def, h]
  have hrow_e : ∀ (t : CliqueTri G) (x : CliqueEdge G → ℝ),
      ∑ e ∈ Finset.univ.filter (fun e => edgeMem G (Sum.inl e) (Sum.inl t)), x e
        = ∑ e, A e t * x e := by
    intro t x
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : edgeMem G (Sum.inl e) (Sum.inl t) <;> simp [hA_def, h]
  have hA : ∀ e t, 0 ≤ A e t := by
    intro e t; rw [hA_def]; dsimp only; split <;> norm_num
  have hr : ∀ e, 0 ≤ residual G e := fun e => le_max_right _ _
  have hcol : ∀ t : CliqueTri G, ∃ e, 0 < A e t := by
    intro t
    refine ⟨⟨(t.val.1, t.val.2.1), t.property.1⟩, ?_⟩
    have hmem : edgeMem G (Sum.inl ⟨(t.val.1, t.val.2.1), t.property.1⟩) (Sum.inl t) := by
      simp only [edgeMem]; tauto
    rw [hA_def]; simp [hmem]
  obtain ⟨w, hw0, hwpack, hwval⟩ :=
    FiniteLP.covering_packing_duality A (residual G) hA hr hcol
  refine ⟨w, ⟨hw0, ?_⟩, ?_⟩
  · intro e
    rw [hrow_t e w]
    exact hwpack e
  · -- the covering value set coincides with the one defining `Mr`
    have hset :
        {v : ℝ | ∃ x : CliqueEdge G → ℝ, (∀ e, 0 ≤ x e) ∧
            (∀ t, 1 ≤ ∑ e, A e t * x e) ∧ v = ∑ e, residual G e * x e}
          = {v : ℝ | ∃ x : CliqueEdge G → ℝ, (∀ e, 0 ≤ x e) ∧
            (∀ t : CliqueTri G,
              1 ≤ ∑ e ∈ Finset.univ.filter (fun e => edgeMem G (Sum.inl e) (Sum.inl t)), x e) ∧
            v = ∑ e, residual G e * x e} := by
      apply Set.ext; intro v; constructor
      · rintro ⟨x, hx0, hxc, rfl⟩
        exact ⟨x, hx0, fun t => by rw [hrow_e t x]; exact hxc t, rfl⟩
      · rintro ⟨x, hx0, hxc, rfl⟩
        exact ⟨x, hx0, fun t => by rw [← hrow_e t x]; exact hxc t, rfl⟩
    rw [hwval, hset]
    rfl
end PaperI.Split
