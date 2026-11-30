-- Prove2me | solution 1 for Annulus.kRho_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:04:25.525707+00:00
-- url     : https://prove2.me/submissions/2aa0932e-a1ac-49d9-8107-8d2c0aa9d034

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
namespace Annulus
theorem _root_.solution : 0 < kRho := by norm_num [kRho]
end Annulus
