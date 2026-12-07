-- Prove2me | solution 2 for Annulus.ang_pieceFam
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:36:42.183991+00:00
-- url     : https://prove2.me/submissions/92591f18-8d7c-409b-8a87-5a542a910a7d

module
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]
theorem solution (P : ι → Plank) {w : ℝ} (hw : 0 < w) (p q : Σ i : ι, Fin (nPieces (P i) w)) :
    (pieceFam P hw p).ang (pieceFam P hw q) = (P p.1).ang (P q.1) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
