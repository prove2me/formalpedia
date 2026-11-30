-- Prove2me | solution 1 for PaperI.Split.weak_cover_duality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:53:18.447747+00:00
-- url     : https://prove2.me/submissions/a2e8e7e4-ce16-489a-af89-1d12a61e970f

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_5a.hex_02.Thm_PaperI_Split_residualCover_one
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
theorem _root_.solution (c : CliqueEdge G → ℝ)
    (y : CliqueTri G → ℝ) (w : CliqueEdge G → ℝ)
    (hy : ∀ t, 0 ≤ y t) (hw : ∀ e, 0 ≤ w e)
    (hdf : ∀ e : CliqueEdge G,
        (∑ t ∈ Finset.univ.filter (fun t => edgeMem G (Sum.inl e) (Sum.inl t)), y t)
          ≤ c e + w e) :
    (∑ t, y t) - (∑ e, w e) ≤ McovObj G c := by
  unfold McovObj
  apply le_csInf
  · exact ⟨_, (fun _ => (1 : ℝ)), residualCover_one G, rfl⟩
  · rintro v ⟨z, hz, rfl⟩
    obtain ⟨hz01, hzcov⟩ := hz
    -- Pointwise lower bound on the objective using dual feasibility.
    have h1 : ∑ e, ((∑ t ∈ Finset.univ.filter (fun t => edgeMem G (Sum.inl e) (Sum.inl t)), y t) - w e) * z e
                ≤ ∑ e, c e * z e := by
      apply Finset.sum_le_sum
      intro e _
      have hze : 0 ≤ z e := (hz01 e).1
      have hde := hdf e
      nlinarith [hde, hze]
    -- Distribute the subtraction.
    have h2 : ∑ e, ((∑ t ∈ Finset.univ.filter (fun t => edgeMem G (Sum.inl e) (Sum.inl t)), y t) - w e) * z e
               = (∑ e, (∑ t ∈ Finset.univ.filter (fun t => edgeMem G (Sum.inl e) (Sum.inl t)), y t) * z e)
                 - (∑ e, w e * z e) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e _
      ring
    -- Fibrewise swap of the double sum over the incidence relation.
    have h3 : (∑ e, (∑ t ∈ Finset.univ.filter (fun t => edgeMem G (Sum.inl e) (Sum.inl t)), y t) * z e)
               = ∑ t : CliqueTri G, y t * (∑ e ∈ Finset.univ.filter (fun e => edgeMem G (Sum.inl e) (Sum.inl t)), z e) := by
      simp_rw [Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : edgeMem G (Sum.inl e) (Sum.inl t) <;> simp [h, mul_comm]
    -- The cover constraint forces each triangle's row to dominate `y t`.
    have h4 : ∑ t : CliqueTri G, y t
               ≤ ∑ t : CliqueTri G, y t * (∑ e ∈ Finset.univ.filter (fun e => edgeMem G (Sum.inl e) (Sum.inl t)), z e) := by
      apply Finset.sum_le_sum
      intro t _
      nlinarith [hzcov t, hy t]
    -- The `z ≤ 1` bound controls the `w` contribution.
    have h5 : ∑ e, w e * z e ≤ ∑ e, w e := by
      apply Finset.sum_le_sum
      intro e _
      nlinarith [hw e, (hz01 e).1, (hz01 e).2]
    linarith [h1, h2, h3, h4, h5]
end PaperI.Split
