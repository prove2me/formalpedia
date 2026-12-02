-- Prove2me | Definitions.hex_01.hex_47.Def_SquareMaximality_Boundary_MarkedCount
-- name    : SquareMaximality_Boundary_MarkedCount
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:21:55.751469+00:00
-- url     : https://prove2.me/theorems/01478ab7-0979-53fa-94ae-3b5be670b5e7
-- title:
--   Marked Count
-- statement:
--   Definitions and structural lemmas for Marked Count, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/MarkedCount.lean

import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_a2.hex_af.Def_SquareMaximality_Multigraph_Trees
import Theorems.hex_c5.hex_ee.Thm_SquareMaximality_Boundary_mem_column
import Theorems.hex_c1.hex_55.Thm_SquareMaximality_Boundary_mem_grid
import Theorems.hex_81.hex_a8.Thm_SquareMaximality_Boundary_mem_row
import Theorems.hex_23.hex_b9.Thm_SquareMaximality_Windows_mem_line
attribute [local simp] SquareMaximality.Boundary.mem_column
attribute [local simp] SquareMaximality.Boundary.mem_grid
attribute [local simp] SquareMaximality.Boundary.mem_row
attribute [local simp] SquareMaximality.Windows.mem_line


set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace Boundary
open Windows
open Multigraph
def occupiedLineEdgeStarts (L : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (Finset.range L).filter fun x => x ∉ B ∧ x + 1 ∉ B
def riseTransitions (L : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (Finset.range L).filter fun x => x ∉ B ∧ x + 1 ∈ B
def fallTransitions (L : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (Finset.range L).filter fun x => x ∈ B ∧ x + 1 ∉ B
def positiveComplementRunStarts (L : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (runStarts L (line L \ B)).erase 0
def nonterminalRiseTransitions (L : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (riseTransitions L B).filter fun x => x + 1 ∉ rightBoundaryRun L B
def terminalRiseTransitions (L : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (riseTransitions L B).filter fun x => x + 1 ∈ rightBoundaryRun L B
def predecessorOccupied (L : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (line L \ B).filter fun x => 0 < x ∧ x - 1 ∉ B
def horizontalOccupiedEdges (R S : ℕ) (V : Finset LatticePoint) :
    Finset (Σ _y : ℕ, ℕ) :=
  (line S).sigma fun y => occupiedLineEdgeStarts R (row R V y)
def verticalOccupiedEdges (R S : ℕ) (V : Finset LatticePoint) :
    Finset (Σ _x : ℕ, ℕ) :=
  (line R).sigma fun x => occupiedLineEdgeStarts S (column S V x)
def occupiedVertices (R S : ℕ) (V : Finset LatticePoint) : Finset LatticePoint :=
  grid R S \ V
abbrev OccupiedVertex (R S : ℕ) (V : Finset LatticePoint) :=
  ↑(occupiedVertices R S V)
abbrev OccupiedEdge (R S : ℕ) (V : Finset LatticePoint) :=
  Sum (↑(horizontalOccupiedEdges R S V)) (↑(verticalOccupiedEdges R S V))
def horizontalLeftVertex {R S : ℕ} {V : Finset LatticePoint}
    (e : ↑(horizontalOccupiedEdges R S V)) : OccupiedVertex R S V := by
  let x := e.1.2
  let y := e.1.1
  have he := Finset.mem_sigma.mp e.2
  have hx := Finset.mem_filter.mp he.2
  have hxlt : x < R := Finset.mem_range.mp hx.1
  have hyS : y ≤ S := mem_line.mp he.1
  refine ⟨(x, y), Finset.mem_sdiff.mpr ⟨mem_grid.mpr ⟨by omega, hyS⟩, ?_⟩⟩
  intro hV
  exact hx.2.1 (mem_row.mpr ⟨by omega, hV⟩)
def horizontalRightVertex {R S : ℕ} {V : Finset LatticePoint}
    (e : ↑(horizontalOccupiedEdges R S V)) : OccupiedVertex R S V := by
  let x := e.1.2
  let y := e.1.1
  have he := Finset.mem_sigma.mp e.2
  have hx := Finset.mem_filter.mp he.2
  have hxlt : x < R := Finset.mem_range.mp hx.1
  have hyS : y ≤ S := mem_line.mp he.1
  refine ⟨(x + 1, y), Finset.mem_sdiff.mpr ⟨mem_grid.mpr ⟨by omega, hyS⟩, ?_⟩⟩
  intro hV
  exact hx.2.2 (mem_row.mpr ⟨by omega, hV⟩)
def verticalBottomVertex {R S : ℕ} {V : Finset LatticePoint}
    (e : ↑(verticalOccupiedEdges R S V)) : OccupiedVertex R S V := by
  let x := e.1.1
  let y := e.1.2
  have he := Finset.mem_sigma.mp e.2
  have hy := Finset.mem_filter.mp he.2
  have hylt : y < S := Finset.mem_range.mp hy.1
  have hxR : x ≤ R := mem_line.mp he.1
  refine ⟨(x, y), Finset.mem_sdiff.mpr ⟨mem_grid.mpr ⟨hxR, by omega⟩, ?_⟩⟩
  intro hV
  exact hy.2.1 (mem_column.mpr ⟨by omega, hV⟩)
def verticalTopVertex {R S : ℕ} {V : Finset LatticePoint}
    (e : ↑(verticalOccupiedEdges R S V)) : OccupiedVertex R S V := by
  let x := e.1.1
  let y := e.1.2
  have he := Finset.mem_sigma.mp e.2
  have hy := Finset.mem_filter.mp he.2
  have hylt : y < S := Finset.mem_range.mp hy.1
  have hxR : x ≤ R := mem_line.mp he.1
  refine ⟨(x, y + 1), Finset.mem_sdiff.mpr ⟨mem_grid.mpr ⟨hxR, by omega⟩, ?_⟩⟩
  intro hV
  exact hy.2.2 (mem_column.mpr ⟨by omega, hV⟩)
def occupiedGridMultigraph (R S : ℕ) (V : Finset LatticePoint) :
    Multigraph.LabeledMultigraph (OccupiedVertex R S V) (OccupiedEdge R S V) where
  ends
    | Sum.inl e => s(horizontalLeftVertex e, horizontalRightVertex e)
    | Sum.inr e => s(verticalBottomVertex e, verticalTopVertex e)
structure GridCellulationCertificate (R S : ℕ) (V : Finset LatticePoint) where
  tree : Finset (OccupiedEdge R S V)
  spanning : (occupiedGridMultigraph R S V).IsSpanningTree tree
  cotreeEquiv :
    {e : OccupiedEdge R S V // e ∉ tree} ≃
      {z : LatticePoint // z ∈ unmarkedFaces R S V}
end Boundary
end SquareMaximality


