-- Prove2me | solution 1 for Auto.thetaTOffcenter_bracket_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:00:52.79247+00:00
-- url     : https://prove2.me/submissions/c192136f-9897-49ab-96ad-25dff0302a10

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) : 0 < bracketBump x := by
  rw [bracketBump]
  positivity
end Auto
