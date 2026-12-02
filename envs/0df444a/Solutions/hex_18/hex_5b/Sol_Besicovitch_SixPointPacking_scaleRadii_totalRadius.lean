-- Prove2me | solution 1 for Besicovitch.SixPointPacking.scaleRadii_totalRadius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:53:12.238764+00:00
-- url     : https://prove2.me/submissions/6bd41d5f-2c84-446f-9911-e788a8f1cd58

module
public import Definitions.hex_e1.hex_25.Def_Besicovitch_SixPoint_Score
public import Definitions.hex_ec.hex_0f.Def_Besicovitch_SixPoint_Scaling
public import Theorems.hex_8c.hex_75.Thm_Besicovitch_SixPointPacking_transport_totalRadius
attribute [local simp] Besicovitch.SixPointPacking.transport_totalRadius



set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped BigOperators
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
open Besicovitch.SixPointPacking
variable {configuration : SixPointConfiguration E}
namespace Besicovitch.SixPointPacking
theorem _root_.solution (packing : SixPointPacking configuration) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (packing.scaleRadii q hq0 hq1).totalRadius = q * packing.totalRadius := by
  simp [totalRadius, scaleRadii, Finset.mul_sum]
end Besicovitch.SixPointPacking
