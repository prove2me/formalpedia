-- Prove2me | Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces
-- name    : SquareMaximality_Boundary_Faces
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:21:07.971964+00:00
-- url     : https://prove2.me/theorems/81f5ace9-279e-5d94-99e5-e3965e4565df
-- title:
--   Faces
-- statement:
--   Definitions and structural lemmas for Faces, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Faces.lean

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Theorems.hex_f1.hex_b9.Thm_SquareMaximality_Boundary_card_encodedVacancies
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
def faceIndices (R S : ℕ) : Finset LatticePoint :=
  validWindowStarts R 1 ×ˢ validWindowStarts S 1
@[simp] theorem mem_faceIndices {R S : ℕ} {z : LatticePoint} :
    z ∈ faceIndices R S ↔ z.1 + 1 ≤ R ∧ z.2 + 1 ≤ S := by
  simp [faceIndices]
@[simp] theorem card_faceIndices (R S : ℕ) :
    (faceIndices R S).card = R * S := by
  have hR : validWindowStarts R 1 = Finset.range R := by
    ext x
    simp [validWindowStarts, line]
    omega
  have hS : validWindowStarts S 1 = Finset.range S := by
    ext y
    simp [validWindowStarts, line]
    omega
  simp [faceIndices, hR, hS]
def faceCorners (z : LatticePoint) : Finset LatticePoint :=
  rectangleWindow z.1 z.2 1 1
@[simp] theorem mem_faceCorners {z w : LatticePoint} :
    w ∈ faceCorners z ↔
      z.1 ≤ w.1 ∧ w.1 ≤ z.1 + 1 ∧ z.2 ≤ w.2 ∧ w.2 ≤ z.2 + 1 := by
  simp [faceCorners]
def markedFaces (R S : ℕ) (V : Finset LatticePoint) : Finset LatticePoint :=
  (faceIndices R S).filter fun z => (faceCorners z ∩ V).Nonempty
def unmarkedFaces (R S : ℕ) (V : Finset LatticePoint) : Finset LatticePoint :=
  faceIndices R S \ markedFaces R S V
@[simp] theorem mem_markedFaces {R S : ℕ} {V : Finset LatticePoint}
    {z : LatticePoint} :
    z ∈ markedFaces R S V ↔
      z.1 + 1 ≤ R ∧ z.2 + 1 ≤ S ∧
        ∃ w ∈ V,
          z.1 ≤ w.1 ∧ w.1 ≤ z.1 + 1 ∧
          z.2 ≤ w.2 ∧ w.2 ≤ z.2 + 1 := by
  simp only [markedFaces, Finset.mem_filter, mem_faceIndices]
  constructor
  · rintro ⟨hz, ⟨w, hw⟩⟩
    have hw' := Finset.mem_inter.mp hw
    exact ⟨hz.1, hz.2, w, hw'.2, (mem_faceCorners.mp hw'.1).1,
      (mem_faceCorners.mp hw'.1).2.1, (mem_faceCorners.mp hw'.1).2.2.1,
      (mem_faceCorners.mp hw'.1).2.2.2⟩
  · rintro ⟨hx, hy, w, hwV, hzx, hx1, hzy, hy1⟩
    exact ⟨⟨hx, hy⟩, ⟨w, Finset.mem_inter.mpr
      ⟨mem_faceCorners.mpr ⟨hzx, hx1, hzy, hy1⟩, hwV⟩⟩⟩
@[simp] theorem mem_unmarkedFaces {R S : ℕ} {V : Finset LatticePoint}
    {z : LatticePoint} :
    z ∈ unmarkedFaces R S V ↔
      z ∈ faceIndices R S ∧ (faceCorners z ∩ V) = ∅ := by
  classical
  simp only [unmarkedFaces, Finset.mem_sdiff, markedFaces, Finset.mem_filter]
  constructor
  · rintro ⟨hz, hnot⟩
    refine ⟨hz, ?_⟩
    apply Finset.not_nonempty_iff_eq_empty.mp
    exact fun hne => hnot ⟨hz, hne⟩
  · rintro ⟨hz, hempty⟩
    exact ⟨hz, fun h => by
      rw [hempty] at h
      exact Finset.not_nonempty_empty h.2⟩
def natManhattanDist (z w : LatticePoint) : ℕ :=
  Nat.dist z.1 w.1 + Nat.dist z.2 w.2
theorem natManhattanDist_comm (z w : LatticePoint) :
    natManhattanDist z w = natManhattanDist w z := by
  simp [natManhattanDist, Nat.dist_comm]
def faceLattice : SimpleGraph LatticePoint where
  Adj z w := natManhattanDist z w = 1
  symm.symm z w h := by
    rwa [natManhattanDist_comm]
  loopless.irrefl z h := by
    simp [natManhattanDist] at h
def faceGraph (U : Finset LatticePoint) : SimpleGraph {z // z ∈ U} :=
  faceLattice.comap Subtype.val
noncomputable instance faceGraphDecidableAdj (U : Finset LatticePoint) :
    DecidableRel (faceGraph U).Adj := Classical.decRel _
noncomputable def fourIminusAdjacency (U : Finset LatticePoint) :
    Matrix {z // z ∈ U} {z // z ∈ U} ℝ := by
  classical
  exact (4 : ℝ) • 1 - (faceGraph U).adjMatrix ℝ
noncomputable def closedFaceWalkCount (U : Finset LatticePoint) (n : ℕ) : ℕ := by
  classical
  exact ∑ z : {p // p ∈ U},
    Fintype.card {w : (faceGraph U).Walk z z // w.length = n}
end Boundary
end SquareMaximality


