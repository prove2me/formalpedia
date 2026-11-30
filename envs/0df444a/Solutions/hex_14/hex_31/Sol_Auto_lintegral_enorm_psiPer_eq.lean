-- Prove2me | solution 1 for Auto.lintegral_enorm_psiPer_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:58:07.42753+00:00
-- url     : https://prove2.me/submissions/52cc08b3-50c8-4a84-a50e-180c5ee1f4f0

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_45.hex_7a.Thm_Auto_psiPer_dilate

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory Set
open scoped ContDiff
namespace Auto
theorem _root_.solution (s : ℕ) :
    ∫⁻ y, ‖psiPer s y‖ₑ = ∫⁻ y, ‖psiPer 0 y‖ₑ := by
  have hpow : (0:ℝ) < (2:ℝ) ^ s := by positivity
  have hne : ((2:ℝ) ^ s) ≠ 0 := ne_of_gt hpow
  have hmeas : Measurable fun y : ℝ ↦ ‖psiPer 0 y‖ₑ :=
    (SchwartzMap.continuous (psiPer 0)).measurable.enorm
  have hchange : (∫⁻ y, ‖psiPer 0 ((2:ℝ) ^ s * y)‖ₑ)
      = ENNReal.ofReal (((2:ℝ) ^ s)⁻¹) * ∫⁻ y, ‖psiPer 0 y‖ₑ := by
    have hmap := MeasureTheory.lintegral_map (μ := volume)
      (f := fun y : ℝ ↦ ‖psiPer 0 y‖ₑ) (g := fun y : ℝ ↦ (2:ℝ) ^ s * y)
      hmeas (measurable_const_mul _)
    rw [Real.map_volume_mul_left hne, MeasureTheory.lintegral_smul_measure] at hmap
    rw [← hmap, abs_of_pos (inv_pos.mpr hpow)]
    rfl
  calc (∫⁻ y, ‖psiPer s y‖ₑ)
      = ∫⁻ y, ENNReal.ofReal ((2:ℝ) ^ s) * ‖psiPer 0 ((2:ℝ) ^ s * y)‖ₑ := by
        refine lintegral_congr fun y ↦ ?_
        rw [psiPer_dilate s y, enorm_smul]
        congr 1
        rw [Real.enorm_eq_ofReal hpow.le]
    _ = ENNReal.ofReal ((2:ℝ) ^ s) * ∫⁻ y, ‖psiPer 0 ((2:ℝ) ^ s * y)‖ₑ :=
        lintegral_const_mul _ (hmeas.comp (measurable_const_mul _))
    _ = ENNReal.ofReal ((2:ℝ) ^ s) * (ENNReal.ofReal (((2:ℝ) ^ s)⁻¹) * ∫⁻ y, ‖psiPer 0 y‖ₑ) := by
        rw [hchange]
    _ = ∫⁻ y, ‖psiPer 0 y‖ₑ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hpow.le, mul_inv_cancel₀ hne,
          ENNReal.ofReal_one, one_mul]
end Auto
