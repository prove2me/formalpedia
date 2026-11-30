-- Prove2me | solution 1 for Auto.aux_coordinateSum_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:33:24.49483+00:00
-- url     : https://prove2.me/submissions/a52695ec-bf72-43ee-8283-7cb220154947

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {d : ℕ} (x y : RealVector d) :
    coordinateSum (x + y) = coordinateSum x + coordinateSum y := by
  simp [coordinateSum, Finset.sum_add_distrib]
end Auto
