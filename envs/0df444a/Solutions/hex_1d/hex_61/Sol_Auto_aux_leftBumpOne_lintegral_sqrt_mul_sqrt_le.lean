-- Prove2me | solution 1 for Auto.aux_leftBumpOne_lintegral_sqrt_mul_sqrt_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:12:29.815137+00:00
-- url     : https://prove2.me/submissions/ef8a9c71-b896-4a97-b543-9ac146812e93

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
theorem _root_.solution {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (p q : α → ℝ≥0∞)
    (hp : AEMeasurable p μ) (hq : AEMeasurable q μ) :
    (∫⁻ x, p x ^ ((2 : ℝ)⁻¹) * q x ^ ((2 : ℝ)⁻¹) ∂μ) ≤
      (∫⁻ x, p x ∂μ) ^ ((2 : ℝ)⁻¹) *
        (∫⁻ x, q x ∂μ) ^ ((2 : ℝ)⁻¹) := by
  have h := ENNReal.lintegral_mul_norm_pow_le hp hq
    (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
    (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
    (by norm_num : (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1)
  simpa using h
end Auto
