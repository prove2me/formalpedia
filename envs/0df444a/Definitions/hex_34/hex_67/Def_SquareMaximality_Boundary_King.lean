-- Prove2me | Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
-- name    : SquareMaximality_Boundary_King
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:21:07.80015+00:00
-- url     : https://prove2.me/theorems/3467f3b4-1543-56bd-a20f-ada1b0a9bbbd
-- title:
--   King
-- statement:
--   Definitions and structural lemmas for King, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/King.lean

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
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
def KingAdjacent (p q : LatticePoint) : Prop :=
  p ≠ q ∧ Nat.dist p.1 q.1 ≤ 1 ∧ Nat.dist p.2 q.2 ≤ 1
theorem kingAdjacent_symm : Std.Symm KingAdjacent := by
  constructor
  intro p q h
  exact ⟨h.1.symm, by simpa [Nat.dist_comm] using h.2.1,
    by simpa [Nat.dist_comm] using h.2.2⟩
def kingGraph (V : Finset LatticePoint) : SimpleGraph {p // p ∈ V} :=
  SimpleGraph.fromRel fun p q => KingAdjacent p.1 q.1
@[simp] theorem kingGraph_adj_iff {V : Finset LatticePoint}
    (p q : {z // z ∈ V}) :
    (kingGraph V).Adj p q ↔ KingAdjacent p.1 q.1 := by
  simp only [kingGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_hpq, hpq | hqp⟩
    · exact hpq
    · exact @Std.Symm.symm _ _ kingAdjacent_symm q.1 p.1 hqp
  · intro hpq
    exact ⟨fun h => hpq.1 (Subtype.ext_iff.mp h), Or.inl hpq⟩
def IsPerimeter (R S : ℕ) (p : LatticePoint) : Prop :=
  p.1 = 0 ∨ p.1 = R ∨ p.2 = 0 ∨ p.2 = S
def IsBoundaryAttached (R S : ℕ) (V : Finset LatticePoint)
    (p : LatticePoint) : Prop :=
  ∃ hp : p ∈ V, ∃ q : {z // z ∈ V},
    IsPerimeter R S q.1 ∧
      (kingGraph V).Reachable ⟨p, hp⟩ q
noncomputable def boundaryVacancies (R S : ℕ) (V : Finset LatticePoint) :
    Finset LatticePoint := by
  classical
  exact V.filter fun p => IsBoundaryAttached R S V p
noncomputable def interiorVacancies (R S : ℕ) (V : Finset LatticePoint) :
    Finset LatticePoint :=
  V \ boundaryVacancies R S V
@[simp] theorem mem_boundaryVacancies {R S : ℕ} {V : Finset LatticePoint}
    {p : LatticePoint} :
    p ∈ boundaryVacancies R S V ↔ IsBoundaryAttached R S V p := by
  classical
  constructor
  · intro hp
    exact (Finset.mem_filter.mp hp).2
  · intro hp
    exact Finset.mem_filter.mpr ⟨by rcases hp with ⟨hpV, _⟩; exact hpV, hp⟩
@[simp] theorem mem_interiorVacancies {R S : ℕ} {V : Finset LatticePoint}
    {p : LatticePoint} :
    p ∈ interiorVacancies R S V ↔ p ∈ V ∧ ¬IsBoundaryAttached R S V p := by
  classical
  simp [interiorVacancies]
end Boundary
end SquareMaximality


