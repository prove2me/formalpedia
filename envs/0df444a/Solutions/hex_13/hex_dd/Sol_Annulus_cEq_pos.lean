-- Prove2me | solution 1 for Annulus.cEq_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:10:25.101386+00:00
-- url     : https://prove2.me/submissions/e1e2f3c6-cb5f-4eef-9559-696ed78d8ecd

module
public import Definitions.hex_51.hex_80.Def_PlanksLean_Overlap_Dense
public import Definitions.hex_de.hex_ca.Def_PlanksLean_Overlap_Vitali
public import Definitions.hex_53.hex_d8.Def_PlanksLean_Overlap_Pruning
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
namespace Annulus
theorem _root_.solution : 0 < cEq := by norm_num [cEq, kGamma, kRho, kDelta]
end Annulus
