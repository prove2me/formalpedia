-- Prove2me | solution 1 for Auto.aux_aToLambda.mToK_oneTensorSquare_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:32:25.604352+00:00
-- url     : https://prove2.me/submissions/ffe58c9d-e199-4179-86ed-28ba6f9b22ea

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Theorems.hex_78.hex_e0.Thm_Auto_aux_integral_realVector_zero


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open Auto.aux_aToLambda
variable {n : ℕ}
namespace Auto.aux_aToLambda
theorem _root_.solution (phi : SchwartzMap ℝ ℝ)
    (u : RealVector 1 × ℝ) :
    mToK 1 (by omega) (fun y : RealVector 1 × RealVector 1 =>
      phi (y.1 0) * phi (y.2 0)) u =
      phi (u.1 0 + u.2) * phi u.2 := by
  unfold mToK
  rw [aux_integral_realVector_zero]
  simp [mToKPoint, lastIndex, coordinateSum]
end Auto.aux_aToLambda
