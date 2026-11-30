-- Prove2me | solution 1 for greenPot_smooth_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:10:58.408183+00:00
-- url     : https://prove2.me/submissions/f0125e4d-794f-47db-a361-dc16c3177c8c

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_9a.hex_0e.Thm_contDiff_logPot_of_smooth
public import Theorems.hex_08.hex_e6.Thm_reflPot_smooth

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate
variable {F : ℂ → ℝ} {M ρ : ℝ}
theorem _root_.solution {X : ℂ → ℝ} (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    (hXc : HasCompactSupport X) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) (hρ₀1 : ρ₀ < 1)
    (hsupp : ∀ x, ρ₀ < ‖x‖ → X x = 0) :
    ∃ R > 1, ContDiffOn ℝ (⊤ : ℕ∞) (greenPot X) (ball 0 R) := by
  obtain ⟨M, hM⟩ := hX.continuous.bounded_above_of_compact_support hXc
  have hb : BddSupp X M ρ₀ := ⟨hX.continuous.aestronglyMeasurable,
    fun x => by simpa using hM x, hsupp⟩
  refine ⟨2 / (1 + ρ₀), by rw [gt_iff_lt, lt_div_iff₀ (by linarith)]; linarith, fun w hw => ?_⟩
  have hw' : ‖w‖ < 2 / (1 + ρ₀) := mem_ball_zero_iff.1 hw
  have hρw : ρ₀ * ‖w‖ < 1 := by
    calc ρ₀ * ‖w‖ ≤ ρ₀ * (2 / (1 + ρ₀)) := mul_le_mul_of_nonneg_left hw'.le hρ₀
      _ < 1 := by rw [mul_div_assoc', div_lt_one (by linarith)]; linarith
  have h1 := (reflPot_smooth hb hρ₀ hρw (n := (⊤ : ℕ∞))).1
  have h2 := (contDiff_logPot_of_smooth hX hXc).contDiffAt (x := w)
  exact ((h1.sub h2).div_const _).contDiffWithinAt
