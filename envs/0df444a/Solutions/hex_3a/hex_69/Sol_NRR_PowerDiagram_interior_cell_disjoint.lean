-- Prove2me | solution 1 for NRR.PowerDiagram.interior_cell_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:39:11.059265+00:00
-- url     : https://prove2.me/submissions/8dfb733b-dea3-4b24-aa5f-d9ab0f3a22df

import Mathlib
import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_d0.hex_58.Def_NRR_PowerDiagram_CellAlgebra
import Definitions.hex_43.hex_07.Def_NRR_PowerDiagram_CellGeometry
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
import Definitions.hex_25.hex_95.Def_NRR_PowerDiagram_CellOverlap
import Theorems.hex_7d.hex_17.Thm_NRR_PowerDiagram_cell_inter_subset_bisector
import Theorems.hex_f0.hex_65.Thm_NRR_Geometry_ConvexBody_interior_subset
import Theorems.hex_09.hex_5d.Thm_NRR_Halfspace_hyperplane_null


set_option autoImplicit true
open NRR MeasureTheory
open scoped RealInnerProductSpace
open NRR NRR.PowerDiagram
variable {n : ℕ}
namespace NRR.PowerDiagram
theorem _root_.solution (s : Fin n → E2) (w : Fin n → ℝ) {i j : Fin n}
    (hij : sepNormal s i j ≠ 0) :
    Disjoint (interior (cell s w i)) (interior (cell s w j)) := by
  have h_interior_subset : interior (cell s w i) ∩ interior (cell s w j) ⊆ {x : E2 | ⟪sepNormal s i j, x⟫ = sepOffset s w i j} := by
    exact Set.Subset.trans ( Set.inter_subset_inter interior_subset interior_subset ) ( cell_inter_subset_bisector s w );
  by_contra h_nonempty_interior;
  obtain ⟨x, hx⟩ : ∃ x, x ∈ interior (cell s w i) ∩ interior (cell s w j) := by
    exact Set.not_disjoint_iff.mp h_nonempty_interior;
  have h_open : IsOpen (interior (cell s w i) ∩ interior (cell s w j)) := by
    exact IsOpen.inter ( isOpen_interior ) ( isOpen_interior );
  have h_measure_zero : MeasureTheory.volume (interior (cell s w i) ∩ interior (cell s w j)) = 0 := by
    exact MeasureTheory.measure_mono_null h_interior_subset ( NRR.Halfspace.hyperplane_null hij _ );
  exact absurd h_measure_zero ( by exact ne_of_gt ( h_open.measure_pos ( MeasureTheory.MeasureSpace.volume ) ⟨ x, hx ⟩ ) )
end NRR.PowerDiagram
