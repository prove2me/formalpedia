-- Prove2me | solution 2 for Auto.aux_leftBumpOne_finset_sqrt_mul_sqrt_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:47:26.691612+00:00
-- url     : https://prove2.me/submissions/6d8284ad-9459-4f35-91dd-29fcf5e47b03

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_1d.hex_61.Thm_Auto_aux_leftBumpOne_lintegral_sqrt_mul_sqrt_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {ι : Type*} (κ : Finset ι)
    (p q : ι → ℝ≥0∞) :
    (∑ i ∈ κ, p i ^ ((2 : ℝ)⁻¹) * q i ^ ((2 : ℝ)⁻¹)) ≤
      (∑ i ∈ κ, p i) ^ ((2 : ℝ)⁻¹) *
        (∑ i ∈ κ, q i) ^ ((2 : ℝ)⁻¹) := by
  classical
  let : MeasurableSpace κ := ⊤
  let p' : κ → ℝ≥0∞ := fun i ↦ p i
  let q' : κ → ℝ≥0∞ := fun i ↦ q i
  have hp : AEMeasurable p' Measure.count := Measurable.aemeasurable (by fun_prop)
  have hq : AEMeasurable q' Measure.count := Measurable.aemeasurable (by fun_prop)
  have h := aux_leftBumpOne_lintegral_sqrt_mul_sqrt_le Measure.count p' q' hp hq
  simpa only [p', q', lintegral_count, tsum_fintype,
    ← Finset.sum_coe_sort κ (fun i ↦ p i ^ ((2 : ℝ)⁻¹) * q i ^ ((2 : ℝ)⁻¹)),
    ← Finset.sum_coe_sort κ p, ← Finset.sum_coe_sort κ q] using h
end Auto
