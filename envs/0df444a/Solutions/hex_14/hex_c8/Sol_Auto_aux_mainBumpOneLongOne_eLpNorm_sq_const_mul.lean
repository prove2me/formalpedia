-- Prove2me | solution 1 for Auto.aux_mainBumpOneLongOne_eLpNorm_sq_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:34:59.560647+00:00
-- url     : https://prove2.me/submissions/60050de5-33b6-4ec4-aa16-5f163a07d46a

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
namespace Auto
theorem _root_.solution {X : Type*} [MeasurableSpace X]
    (c : ℝ) (hc : 0 ≤ c) (g : X → ℝ) (mu : Measure X) :
    eLpNorm (fun x => c * g x) 2 mu ^ 2 =
      ENNReal.ofReal (c ^ 2) * eLpNorm g 2 mu ^ 2 := by
  change eLpNorm (c • g) 2 mu ^ 2 = _
  rw [eLpNorm_const_smul]
  have hnorm : ‖c‖ₑ = ENNReal.ofReal c := by
    change (↑‖c‖₊ : ℝ≥0∞) = ENNReal.ofReal c
    rw [ENNReal.ofReal]
    congr
    exact (Real.nnnorm_of_nonneg hc).trans (Real.toNNReal_of_nonneg hc).symm
  rw [hnorm, mul_pow, ← ENNReal.ofReal_pow hc]
end Auto
