-- Prove2me | solution 1 for Auto.phiFour_T_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:13:41.620248+00:00
-- url     : https://prove2.me/submissions/cbff631b-79ce-4e7e-92f5-2108ea10fdd3

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_fc.hex_90.Thm_Auto_aux_phiFour_T_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) (k : ℤ) :
    aux_sd_T (windowBasedBumpFunctions.phiFour b k) =
      fun x : ℝ => (2 : ℝ) ^ k *
        (aux_sd_T (windowBasedBumpFunctions.thetaTilde b) (x - (2 : ℝ) ^ (-k)) +
          (2 : ℝ) ^ (-k) *
            windowBasedBumpFunctions.theta b (x - (2 : ℝ) ^ (-k))) :=
  aux_phiFour_T_eq b k
end Auto
