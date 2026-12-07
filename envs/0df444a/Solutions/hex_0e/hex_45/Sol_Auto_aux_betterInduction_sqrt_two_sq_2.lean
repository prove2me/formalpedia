-- Prove2me | solution 2 for Auto.aux_betterInduction.sqrt_two_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:42.190236+00:00
-- url     : https://prove2.me/submissions/7b41abdc-d852-425d-af65-e0dc0eb47318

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
theorem solution : (Real.sqrt 2) ^ (2 : ℕ) = (2 : ℝ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
