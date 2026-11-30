-- Prove2me | solution 1 for CompanionTheory.Lime.T3.entry_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:59:10.452437+00:00
-- url     : https://prove2.me/submissions/2f32d151-6ed7-49c4-8f69-43550b389c56

import Definitions.hex_09.hex_7e.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FrobeniusBoundOfMulNearOne
import Definitions.hex_ab.hex_b4.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_OneLeHsG
import Theorems.hex_fb.hex_78.Thm_Formalism_REAL_f1auxiliary_entry_le
import Theorems.hex_f7.hex_e6.Thm_Formalism_REAL_frobenius_eq_norm_sq
import Theorems.hex_77.hex_1f.Thm_Formalism_REAL_norm_one_matrix_eq_sqrt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Metric Formalism.REAL
open scoped ENNReal
noncomputable section
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.T3
open scoped Matrix.Norms.Frobenius
namespace CompanionTheory.Lime.T3
theorem _root_.solution {n : ℕ} {g u : Matrix (Fin n) (Fin n) ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hg : hs g ≤ R ^ 2) (hu : hs (u - 1) ≤ (1 / 2) ^ 2) (i j : Fin n) : ‖(g * u) i j‖ ≤ R * (Real.sqrt n + 1) := by
  rw [frobenius_eq_norm_sq] at hg hu
  have hg' : ‖g‖ ≤ R := (pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).1 hg
  have hu1 : ‖u - 1‖ ≤ 1 / 2 := (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 hu
  have hu' : ‖u‖ ≤ Real.sqrt n + 1 := by
    calc ‖u‖ = ‖1 + (u - 1)‖ := by rw [add_sub_cancel]
      _ ≤ ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ + ‖u - 1‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_one_matrix_eq_sqrt]; linarith
  have he : ‖(g * u) i j‖ ≤ ‖g * u‖ := by
    have := f1auxiliary_entry_le (g * u) i j
    rw [frobenius_eq_norm_sq] at this
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  calc ‖(g * u) i j‖ ≤ ‖g * u‖ := he
    _ ≤ ‖g‖ * ‖u‖ := Matrix.frobenius_norm_mul _ _
    _ ≤ R * (Real.sqrt n + 1) := by gcongr
end CompanionTheory.Lime.T3
