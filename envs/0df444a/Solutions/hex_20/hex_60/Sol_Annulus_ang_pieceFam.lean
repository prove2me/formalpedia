-- Prove2me | solution 1 for Annulus.ang_pieceFam
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:26:39.834998+00:00
-- url     : https://prove2.me/submissions/ed413213-da75-4460-bf82-88d7d1bd6c6e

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
namespace Annulus
theorem _root_.solution (P : ι → Plank) {w : ℝ} (hw : 0 < w) (p q : Σ i : ι, Fin (nPieces (P i) w)) :
    (pieceFam P hw p).ang (pieceFam P hw q) = (P p.1).ang (P q.1) := rfl
end Annulus
