-- Prove2me | solution 1 for UnitaryProducts.PaperProof.chord_radius_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:09:38.711153+00:00
-- url     : https://prove2.me/submissions/f7266d8c-a131-438e-9900-ae12c6e5a06d

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Theorems.hex_83.hex_13.Thm_UnitaryProducts_Prose_chord_square_antitone
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set MeasureTheory
open UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution {w φ u : ℝ} (hw : w < 2 * π)
    (hφ : |φ| ≤ w / 2) (hu : u ∈ Icc (0 : ℝ) 1) :
    radius w (2 * u - 1) ≤
      1 - (1 - (2 * u - 1) ^ 2) * Real.sin (φ / 2) ^ 2 := by
  have h := chord_square_antitone hu (abs_nonneg φ) hφ (by linarith : w / 2 ≤ π)
  have habs : Real.sin (|φ| / 2) ^ 2 = Real.sin (φ / 2) ^ 2 := by
    rcases le_total 0 φ with hp | hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn, neg_div, Real.sin_neg, neg_sq]
  rw [habs, show w / 2 / 2 = w / 4 by ring] at h
  dsimp [radius]
  linear_combination h + Real.cos_sq_add_sin_sq (w / 4)
end UnitaryProducts.PaperProof
