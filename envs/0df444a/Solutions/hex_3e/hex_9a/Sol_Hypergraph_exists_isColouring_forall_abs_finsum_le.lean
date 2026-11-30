-- Prove2me | solution 1 for Hypergraph.exists_isColouring_forall_abs_finsum_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:34:06.220625+00:00
-- url     : https://prove2.me/submissions/47111cc6-4399-4ae0-ad60-3f373b1b74f4

module
public import Definitions.hex_2d.hex_81.Def_Komlos_Main
public import Definitions.hex_ae.hex_4c.Def_Komlos_BeckFiala
public import Theorems.hex_37.hex_e5.Thm_Hypergraph_incidenceMatrix_apply
public import Theorems.hex_66.hex_ee.Thm_Hypergraph_discrepancy_incidenceMatrix_le
public import Theorems.hex_ba.hex_d3.Thm_Komlos_colouringDiscrepancy_le_iff
public import Theorems.hex_66.hex_62.Thm_Komlos_cubeP_apply
public import Theorems.hex_ab.hex_5f.Thm_Komlos_cubeP_neg
public import Theorems.hex_15.hex_38.Thm_Komlos_discrepancy_le_iff
public import Theorems.hex_57.hex_b0.Thm_Komlos_gridEmb_apply
public import Theorems.hex_fd.hex_9c.Thm_Komlos_gridF_neg
public import Theorems.hex_e5.hex_17.Thm_Komlos_push_apply
public import Theorems.hex_86.hex_12.Thm_Komlos_tent_neg
public import Theorems.hex_20.hex_e1.Thm_Komlos_tent_zero
public import Theorems.hex_fb.hex_a0.Thm_Komlos_tr_zero
attribute [local simp] Komlos.cubeP_apply
attribute [local simp] Komlos.cubeP_neg
attribute [local simp] Komlos.gridEmb_apply
attribute [local simp] Komlos.gridF_neg
attribute [local simp] Komlos.push_apply
attribute [local simp] Komlos.tent_neg
attribute [local simp] Komlos.tent_zero
attribute [local simp] Komlos.tr_zero



set_option autoImplicit true
@[expose] public section
public section
open Hypergraph
open Komlos Finset
variable {α : Type*} {H : Hypergraph α}
namespace Hypergraph
theorem _root_.solution {t : ℕ} (hV : V(H).Finite)
    (hdeg : ∀ x ∈ V(H), {e ∈ E(H) | x ∈ e}.ncard ≤ t) :
    ∃ χ : α → ℝ, IsColouring χ ∧ ∀ e ∈ E(H), |∑ᶠ x ∈ e, χ x| ≤ 36 * Real.sqrt t := by
  classical
  obtain ⟨ε, hε, hbd⟩ := discrepancy_le_iff.1 (discrepancy_incidenceMatrix_le hV hdeg)
  rw [colouringDiscrepancy_le_iff (by positivity)] at hbd
  let χ : α → ℝ := fun x ↦ if hx : x ∈ V(H) then ε ⟨x, hV.mem_toFinset.2 hx⟩ else 1
  refine ⟨χ, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ V(H)
    · simpa only [χ, hx, ↓reduceDIte] using hε _
    · simp [χ, hx]
  · intro e he
    refine le_of_eq_of_le ?_ (hbd ⟨e, (edgeSet_finite hV).mem_toFinset.2 he⟩)
    rw [finsum_mem_eq_sum_of_subset χ (t := hV.toFinset.filter (· ∈ e)) ?_
      (by simp), sum_filter, ← sum_coe_sort]
    · congr 1
      congr with i
      simp [incidenceMatrix_apply, χ, hV.mem_toFinset.1 i.2]
    · intro x hx
      simpa using ⟨subset_vertexSet_of_mem_edgeSet he hx.1, hx.1⟩
end Hypergraph
