-- Prove2me | solution 2 for Auto.aux_shortLong_finset_log_integral_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:24:47.16221+00:00
-- url     : https://prove2.me/submissions/5893da3a-5d82-4087-ae5a-7addcb76c8ca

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
theorem _root_.solution
    (κ : Finset ℤ) (g : ℤ → ℝ → ℝ≥0∞)
    (hg : ∀ k ∈ κ, AEMeasurable (g k) (volume.restrict (Set.Icc (1 : ℝ) 2)))
    (B : ℝ≥0∞)
    (hpoint : ∀ᵐ t ∂(volume.restrict (Set.Icc (1 : ℝ) 2)),
      ∑ k ∈ κ, g k t ≤ B) :
    (∑ k ∈ κ, ∫⁻ t in Set.Icc (1 : ℝ) 2,
      g k t * ENNReal.ofReal t⁻¹) ≤ B := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (1 : ℝ) 2)
  have hweight : AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal t⁻¹) μ :=
    (ENNReal.measurable_ofReal.comp measurable_inv).aemeasurable
  calc
    (∑ k ∈ κ, ∫⁻ t in Set.Icc (1 : ℝ) 2,
        g k t * ENNReal.ofReal t⁻¹) =
        ∫⁻ t in Set.Icc (1 : ℝ) 2,
          ∑ k ∈ κ, g k t * ENNReal.ofReal t⁻¹ := by
      rw [MeasureTheory.lintegral_finsetSum']
      intro k hk
      exact (hg k hk).mul hweight
    _ = ∫⁻ t in Set.Icc (1 : ℝ) 2,
          (∑ k ∈ κ, g k t) * ENNReal.ofReal t⁻¹ := by
      apply lintegral_congr_ae
      filter_upwards with t
      rw [Finset.sum_mul]
    _ ≤ ∫⁻ _t in Set.Icc (1 : ℝ) 2, B := by
      apply lintegral_mono_ae
      filter_upwards [hpoint, self_mem_ae_restrict measurableSet_Icc] with t ht hmem
      have htpos : 0 < t := lt_of_lt_of_le zero_lt_one hmem.1
      have htinv : t⁻¹ ≤ 1 := (inv_le_one₀ htpos).mpr hmem.1
      calc
        (∑ k ∈ κ, g k t) * ENNReal.ofReal t⁻¹ ≤
            B * ENNReal.ofReal t⁻¹ := mul_le_mul_left ht _
        _ ≤ B * 1 := by
          simpa using mul_le_mul_right (ENNReal.ofReal_le_ofReal htinv) B
        _ = B := mul_one _
    _ = B := by
      rw [MeasureTheory.lintegral_const]
      simp [Real.volume_Icc]
      norm_num
end Auto
