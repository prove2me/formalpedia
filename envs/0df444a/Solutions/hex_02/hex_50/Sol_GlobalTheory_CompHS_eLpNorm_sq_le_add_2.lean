-- Prove2me | solution 2 for GlobalTheory.CompHS.eLpNorm_sq_le_add
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T15:08:27.537488+00:00
-- url     : https://prove2.me/submissions/5c5e582a-589f-4589-af56-e81a7e36f90c

import Mathlib
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Definitions.hex_e2.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemSpanCuspOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompHS
open NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open GlobalTheory.AllWt
open scoped ENNReal Classical
theorem _root_.solution {α : Type} [MeasurableSpace α] {μ : Measure α} (hμ : μ Set.univ ≤ 1) {f g : α → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ a, f a ^ 2 ≤ g a ^ 2 + C) : eLpNorm f 2 μ ^ 2 ≤ eLpNorm g 2 μ ^ 2 + ENNReal.ofReal C := by
  have key : ∀ h : α → ℝ, eLpNorm h 2 μ ^ 2 = ∫⁻ x, ‖h x‖ₑ ^ (2:ℝ) ∂μ := by
    intro h
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [key, key]
  calc ∫⁻ x, ‖f x‖ₑ ^ (2:ℝ) ∂μ ≤ ∫⁻ x, (‖g x‖ₑ ^ (2:ℝ) + ENNReal.ofReal C) ∂μ := by
        apply lintegral_mono; intro a; dsimp only
        have := h a
        rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
          ← ENNReal.ofReal_add (by positivity) hC]
        apply ENNReal.ofReal_le_ofReal
        rw [Real.rpow_two, Real.rpow_two, sq_abs, sq_abs]; exact this
    _ = ∫⁻ x, ‖g x‖ₑ ^ (2:ℝ) ∂μ + ENNReal.ofReal C * μ Set.univ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const]
    _ ≤ _ := by
        gcongr
        calc ENNReal.ofReal C * μ Set.univ ≤ ENNReal.ofReal C * 1 := by gcongr
          _ = _ := mul_one _
