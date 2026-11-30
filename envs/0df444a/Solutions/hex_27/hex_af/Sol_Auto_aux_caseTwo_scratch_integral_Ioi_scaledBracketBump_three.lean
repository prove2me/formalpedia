-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_integral_Ioi_scaledBracketBump_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:21:56.031791+00:00
-- url     : https://prove2.me/submissions/788e5e93-fdae-4563-ae35-9dde95496420

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_48.hex_90.Thm_Auto_aux_caseTwo_scratch_integral_Ioi_scaledBracketBumpReal_three
public import Theorems.hex_4c.hex_93.Thm_Auto_aux_caseTwo_scratch_scaledBracketBump_nat_eq_real

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
namespace Auto.aux_caseTwo
theorem _root_.solution
    (s a : ℝ) (hs : 0 < s) (ha : 0 ≤ a) :
    ∫ x : ℝ in Set.Ioi a, scaledBracketBump 3 s x =
      (1 / 2 : ℝ) * s * scaledBracketBump 2 s a := by
  have h := scratch_integral_Ioi_scaledBracketBumpReal_three s a hs ha
  convert h using 1 <;> norm_num [scratch_scaledBracketBump_nat_eq_real]
end Auto.aux_caseTwo
