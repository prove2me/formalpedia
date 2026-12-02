-- Prove2me | solution 1 for Besicovitch.Example.graphMap_image_Ico_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:06:42.16634+00:00
-- url     : https://prove2.me/submissions/a8edd8dd-c417-4864-af11-ce0c8aaa9cd7

module
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
public import Definitions.hex_88.hex_ef.Def_Besicovitch_Example_Cover
public import Theorems.hex_4a.hex_00.Thm_Besicovitch_Example_exists_cell_of_mem

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {n : ℕ} (a b : ℝ) :
    graphMap '' Ico a b ⊆
      ⋃ k : Fin (cellCount n a b), graphMap '' cell n (cellIndex n a + k) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨k, hk⟩ := exists_cell_of_mem (n := n) hx
  exact mem_iUnion.mpr ⟨k, mem_image_of_mem _ hk⟩
end Besicovitch.Example
