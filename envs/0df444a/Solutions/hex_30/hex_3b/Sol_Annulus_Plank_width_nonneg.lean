-- Prove2me | solution 1 for Annulus.Plank.width_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:11:01.917454+00:00
-- url     : https://prove2.me/submissions/3308852e-0273-4abd-b3e8-aa7161a00d77

module
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Definitions.hex_62.hex_2e.Def_PlanksLean_Overlap_Basic

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
open Annulus.Plank
namespace Annulus.Plank
theorem _root_.solution (P : Plank) : 0 ≤ P.width := by
  have := P.a_le_b; unfold width; linarith
end Annulus.Plank
