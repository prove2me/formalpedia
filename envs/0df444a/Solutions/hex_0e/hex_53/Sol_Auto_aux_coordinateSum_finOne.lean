-- Prove2me | solution 1 for Auto.aux_coordinateSum_finOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:33:54.203937+00:00
-- url     : https://prove2.me/submissions/7e3bf100-1c97-459e-b3d3-92f0452aa560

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
theorem _root_.solution (x : RealVector 1) : coordinateSum x = x 0 := by
  simp [coordinateSum]
end Auto
