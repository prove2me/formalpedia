-- Prove2me | Definitions.hex_ea.hex_c8.Def_SquareMaximality_Boundary_KingRuns
-- name    : SquareMaximality_Boundary_KingRuns
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:21:51.702132+00:00
-- url     : https://prove2.me/theorems/eac844c0-538a-5022-bee6-9aa570fc93c1
-- title:
--   King Runs
-- statement:
--   Definitions and structural lemmas for King Runs, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/KingRuns.lean

import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_80.hex_50.Def_SquareMaximality_Boundary_SlidingInjection
import Theorems.hex_f1.hex_b9.Thm_SquareMaximality_Boundary_card_encodedVacancies
import Theorems.hex_72.hex_90.Thm_SquareMaximality_Boundary_column_subset_line
import Theorems.hex_c5.hex_ee.Thm_SquareMaximality_Boundary_mem_column
import Theorems.hex_2d.hex_76.Thm_SquareMaximality_Boundary_mem_encodedVacancies
import Theorems.hex_c1.hex_55.Thm_SquareMaximality_Boundary_mem_grid
import Theorems.hex_91.hex_0a.Thm_SquareMaximality_Boundary_mem_horizontalSection
import Theorems.hex_a5.hex_78.Thm_SquareMaximality_Boundary_mem_rectangleWindow
import Theorems.hex_81.hex_a8.Thm_SquareMaximality_Boundary_mem_row
import Theorems.hex_94.hex_6d.Thm_SquareMaximality_Boundary_mem_runStarts
import Theorems.hex_5b.hex_c9.Thm_SquareMaximality_Boundary_ofNatPoint_fst
import Theorems.hex_5c.hex_e2.Thm_SquareMaximality_Boundary_ofNatPoint_mem_standardRectangle
import Theorems.hex_2e.hex_a6.Thm_SquareMaximality_Boundary_ofNatPoint_snd
import Theorems.hex_66.hex_93.Thm_SquareMaximality_Windows_mem_internalRunStarts
import Theorems.hex_5f.hex_c0.Thm_SquareMaximality_Windows_mem_intervalComponent
import Theorems.hex_23.hex_b9.Thm_SquareMaximality_Windows_mem_line
import Theorems.hex_7a.hex_82.Thm_SquareMaximality_Windows_mem_meetingWindowStarts
import Theorems.hex_fc.hex_17.Thm_SquareMaximality_Windows_mem_rightBoundaryRun
import Theorems.hex_80.hex_b6.Thm_SquareMaximality_Windows_mem_validWindowStarts
import Theorems.hex_a3.hex_bf.Thm_SquareMaximality_Windows_mem_window
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
attribute [local simp] SquareMaximality.Boundary.card_encodedVacancies
attribute [local simp] SquareMaximality.Boundary.mem_column
attribute [local simp] SquareMaximality.Boundary.mem_encodedVacancies
attribute [local simp] SquareMaximality.Boundary.mem_grid
attribute [local simp] SquareMaximality.Boundary.mem_horizontalSection
attribute [local simp] SquareMaximality.Boundary.mem_rectangleWindow
attribute [local simp] SquareMaximality.Boundary.mem_row
attribute [local simp] SquareMaximality.Boundary.mem_runStarts
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_fst
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_mem_standardRectangle
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_snd
attribute [local simp] SquareMaximality.Windows.mem_internalRunStarts
attribute [local simp] SquareMaximality.Windows.mem_intervalComponent
attribute [local simp] SquareMaximality.Windows.mem_line
attribute [local simp] SquareMaximality.Windows.mem_meetingWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_rightBoundaryRun
attribute [local simp] SquareMaximality.Windows.mem_validWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_window
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj
attribute [local simp] SquareMaximality.translateFinset_rectangle_to_origin


set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace Boundary
open Windows
def runStartCandidates (B : Finset ℕ) (y : ℕ) : Finset ℕ :=
  (line y).filter fun a => Finset.Icc a y ⊆ B
theorem runStartCandidates_nonempty {B : Finset ℕ} {y : ℕ}
    (hy : y ∈ B) : (runStartCandidates B y).Nonempty := by
  refine ⟨y, ?_⟩
  simp only [runStartCandidates, Finset.mem_filter, mem_line]
  refine ⟨le_rfl, ?_⟩
  simpa using hy
noncomputable def pointRunStart (B : Finset ℕ) (y : ℕ) : ℕ := by
  classical
  exact if hy : y ∈ B then
    (runStartCandidates B y).min' (runStartCandidates_nonempty hy)
  else 0
theorem pointRunStart_mem_candidates {B : Finset ℕ} {y : ℕ}
    (hy : y ∈ B) : pointRunStart B y ∈ runStartCandidates B y := by
  classical
  simp only [pointRunStart, dif_pos hy]
  exact Finset.min'_mem _ _
theorem pointRunStart_le {B : Finset ℕ} {y : ℕ}
    (hy : y ∈ B) : pointRunStart B y ≤ y := by
  exact (Finset.mem_filter.mp (pointRunStart_mem_candidates hy)).1 |> mem_line.mp
theorem pointRunStart_segment {B : Finset ℕ} {y : ℕ}
    (hy : y ∈ B) : Finset.Icc (pointRunStart B y) y ⊆ B := by
  exact (Finset.mem_filter.mp (pointRunStart_mem_candidates hy)).2
theorem pointRunStart_mem {B : Finset ℕ} {y : ℕ}
    (hy : y ∈ B) : pointRunStart B y ∈ B := by
  exact pointRunStart_segment hy (by simp [pointRunStart_le hy])
theorem pointRunStart_zero_or_pred_not_mem {B : Finset ℕ} {y : ℕ}
    (hy : y ∈ B) :
    pointRunStart B y = 0 ∨ pointRunStart B y - 1 ∉ B := by
  classical
  by_cases hzero : pointRunStart B y = 0
  · exact Or.inl hzero
  · right
    intro hpred
    have hpos : 0 < pointRunStart B y := by omega
    have hcandidate : pointRunStart B y - 1 ∈ runStartCandidates B y := by
      simp only [runStartCandidates, Finset.mem_filter, mem_line]
      refine ⟨(Nat.sub_le _ _).trans (pointRunStart_le hy), ?_⟩
      intro z hz
      simp only [Finset.mem_Icc] at hz
      by_cases hzpred : z = pointRunStart B y - 1
      · simpa [hzpred] using hpred
      · apply pointRunStart_segment hy
        simp only [Finset.mem_Icc]
        omega
    have hmin : pointRunStart B y ≤ pointRunStart B y - 1 := by
      simpa only [pointRunStart, dif_pos hy] using
        (Finset.min'_le (runStartCandidates B y) _ hcandidate)
    omega
theorem pointRunStart_mem_runStarts {L y : ℕ} {B : Finset ℕ}
    (hB : B ⊆ line L) (hy : y ∈ B) : pointRunStart B y ∈ runStarts L B := by
  rw [mem_runStarts]
  exact ⟨mem_line.mp (hB (pointRunStart_mem hy)), pointRunStart_mem hy,
    pointRunStart_zero_or_pred_not_mem hy⟩
theorem point_mem_column_of_mem_grid {R S : ℕ} {V : Finset LatticePoint}
    (hV : V ⊆ grid R S) (p : {z // z ∈ V}) :
    p.1.2 ∈ column S V p.1.1 := by
  have hpGrid := mem_grid.mp (hV p.2)
  exact mem_column.mpr ⟨hpGrid.2, p.2⟩
noncomputable def runVertexOfPoint {R S : ℕ} {V : Finset LatticePoint}
    (hV : V ⊆ grid R S) (p : {z // z ∈ V}) : RunVertex R S V := by
  classical
  refine ⟨⟨p.1.1, pointRunStart (column S V p.1.1) p.1.2⟩, ?_⟩
  simp only [verticalRuns, Finset.mem_sigma]
  have hpGrid := mem_grid.mp (hV p.2)
  exact ⟨mem_line.mpr hpGrid.1,
    pointRunStart_mem_runStarts (column_subset_line S V p.1.1)
      (point_mem_column_of_mem_grid hV p)⟩
def asBoundaryVacancy
    {R S : ℕ} {V : Finset LatticePoint} {p : {z // z ∈ V}}
    (hp : IsBoundaryAttached R S V p.1) :
    {z // z ∈ boundaryVacancies R S V} :=
  ⟨p.1, mem_boundaryVacancies.mpr hp⟩
end Boundary
end SquareMaximality


