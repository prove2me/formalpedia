-- Prove2me | solution 1 for Annulus.holeF_subset_pieceFam
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:26:05.94098+00:00
-- url     : https://prove2.me/submissions/e16dfd3a-da35-4fcd-8d06-73917e26e10f

module
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx
public import Theorems.hex_57.hex_f6.Thm_Annulus_piece_subset_enlarged

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]
namespace Annulus
theorem _root_.solution (P : ι → Plank) {w : ℝ} (hw : 0 < w) :
    holeF P ⊆ holeF (pieceFam P hw) ∪ ⋃ i, ((enlarged (P i) w \ (P i).carrier) ∩ unitDisk) := by
  rintro x ⟨hxD, hx⟩
  by_cases h : x ∈ holeF (pieceFam P hw)
  · exact Or.inl h
  · right
    simp only [holeF, mem_diff, not_and, not_not, mem_iUnion] at h hx
    obtain ⟨p, hp⟩ := h hxD
    exact mem_iUnion.2 ⟨p.1, ⟨piece_subset_enlarged _ hw p.2.2 hp, fun h' => hx ⟨p.1, h'⟩⟩, hxD⟩
end Annulus
