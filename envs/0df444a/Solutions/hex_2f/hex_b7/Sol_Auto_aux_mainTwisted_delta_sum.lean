-- Prove2me | solution 1 for Auto.aux_mainTwisted_delta_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:50:58.405846+00:00
-- url     : https://prove2.me/submissions/0c95582c-4d4a-4eca-874b-86ee4678d289

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
open Filter Finset Topology
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) (N : ℕ) :
    ∑ q ∈ Finset.range N, aux_mainTwisted_delta b q =
      b.smoothingPartialSum N - b.smoothingPartialSum 0 := by
  funext x
  simp only [Finset.sum_apply, aux_mainTwisted_delta]
  exact Finset.sum_range_sub (fun N => b.smoothingPartialSum N x) N
end Auto
