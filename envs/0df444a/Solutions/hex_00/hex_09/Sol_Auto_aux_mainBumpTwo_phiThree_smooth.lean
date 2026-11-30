-- Prove2me | solution 1 for Auto.aux_mainBumpTwo_phiThree_smooth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:32:06.134141+00:00
-- url     : https://prove2.me/submissions/2e2f6bc7-37f4-461b-93b0-7daf2de26589

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_d4.hex_c3.Thm_Auto_phiThreeSchwartz_apply


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions)
    (k : ℤ) : ContDiff ℝ 1 (windowBasedBumpFunctions.phiThree b k) := by
  have hfun : windowBasedBumpFunctions.phiThree b k =
      fun x : ℝ ↦ phiThreeSchwartz b k x := by
    funext x
    exact (phiThreeSchwartz_apply b k x).symm
  rw [hfun]
  exact (phiThreeSchwartz b k).smooth 1
end Auto
