-- Prove2me | solution 1 for Auto.aux_mainTwisted_s0_expand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:54:01.269151+00:00
-- url     : https://prove2.me/submissions/031fa73a-2b7d-450b-b08a-1123b927b9c8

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
theorem _root_.solution (b : windowBasedBumpFunctions) :
    b.smoothingPartialSum 0 =
      fun x => b.phi0 x +
        (windowBasedBumpFunctions.phiZero b (-2) x +
          (windowBasedBumpFunctions.phiZero b (-1) x +
            windowBasedBumpFunctions.phiZero b 0 x)) := by
  funext x
  simp only [windowBasedBumpFunctions.smoothingPartialSum, aux_integerIntervalSum]
  have hset : Finset.Icc (-2 : ℤ) 0 = {-2, -1, 0} := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  change b.phi0 x + (∑ j ∈ Finset.Icc (-2 : ℤ) 0, b.phiZero j x) +
      (∑ j ∈ Finset.Icc (0 : ℤ) (-1),
        (b.phiOne j x + b.phiTwo j x)) = _
  rw [hset]
  simp
end Auto
