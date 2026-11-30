-- Prove2me | solution 1 for Auto.aux_vanishingDiagonalDirection_coords
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:03:52.742209+00:00
-- url     : https://prove2.me/submissions/ed27d6ca-7df3-4f6c-a6b0-c166a9aa7c93

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (v : RealPlane) (q : ℝ) :
    ((WithLp.toLp 2 ![v.1, v.2] : EuclideanSpace ℝ (Fin 2)) -
      q • aux_vanishingDiagonalDirection) 0 = v.1 - q ∧
    ((WithLp.toLp 2 ![v.1, v.2] : EuclideanSpace ℝ (Fin 2)) -
      q • aux_vanishingDiagonalDirection) 1 = v.2 - q := by
  constructor <;> simp [aux_vanishingDiagonalDirection]
end Auto
