-- Prove2me | solution 1 for Annulus.relWidthMeasure_inter_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:51.179712+00:00
-- url     : https://prove2.me/submissions/2f17df13-ff81-4f5e-896e-30749499dcbf

module
public import Mathlib
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Theorems.hex_76.hex_da.Thm_Annulus_relWidthMeasure_ball_compl

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution (S : Set Plane) :
    relWidthMeasure (S ∩ ball 0 1) = relWidthMeasure S :=
  measure_inter_conull relWidthMeasure_ball_compl
end Annulus
