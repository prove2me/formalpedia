-- Prove2me | solution 1 for Auto.aux_phiJ_ann3_subset_ann6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:30:39.19765+00:00
-- url     : https://prove2.me/submissions/d0bd496b-2786-404e-8355-0c428f5ee7dc

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution :
    Auto.aux_annulusOne 1 ((2 : ℝ) ^ 3) ⊆
      Auto.aux_annulusOne 1 ((2 : ℝ) ^ 6) := by
  intro x hx
  change 1 / ((2 : ℝ) ^ 3) ≤ |x| ∧ |x| ≤ ((2 : ℝ) ^ 3) * 1 at hx
  change 1 / ((2 : ℝ) ^ 6) ≤ |x| ∧ |x| ≤ ((2 : ℝ) ^ 6) * 1
  norm_num at hx ⊢
  constructor
  · nlinarith [hx.1]
  · nlinarith [hx.2]
end Auto
