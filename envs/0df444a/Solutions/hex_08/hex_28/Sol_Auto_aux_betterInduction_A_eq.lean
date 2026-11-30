-- Prove2me | solution 1 for Auto.aux_betterInduction.A_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:38:18.472591+00:00
-- url     : https://prove2.me/submissions/7681caf4-8ebd-4bfa-8cf3-8bd8ca44d6cd

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_d5.hex_43.Thm_Auto_aux_betterInduction_sqrt_product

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
theorem _root_.solution : A = (18 : ℝ) * (2 : ℝ) ^ (173 : ℕ) := by
  unfold A
  rw [sqrt_product]
  norm_num
end Auto.aux_betterInduction
