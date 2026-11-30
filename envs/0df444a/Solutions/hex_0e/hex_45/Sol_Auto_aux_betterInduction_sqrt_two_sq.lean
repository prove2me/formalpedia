-- Prove2me | solution 1 for Auto.aux_betterInduction.sqrt_two_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:43:14.933484+00:00
-- url     : https://prove2.me/submissions/6a1e2012-101f-4b66-999d-d885336a11ff

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
open Auto.aux_betterInduction
namespace Auto.aux_betterInduction
theorem _root_.solution : (Real.sqrt 2) ^ (2 : ℕ) = (2 : ℝ) := by
  rw [Real.sq_sqrt]
  norm_num
end Auto.aux_betterInduction
