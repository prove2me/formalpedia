-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.step_phase_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:30:02.859897+00:00
-- url     : https://prove2.me/submissions/b1bc74d7-b116-41f9-887a-7648160f95ad

module
public import Definitions.hex_35.hex_68.Def_UnitaryProducts_PaperProof_SpinRemainders
public import Definitions.hex_2f.hex_d3.Def_UnitaryProducts_PaperProof_SpinUniform
public import Theorems.hex_2f.hex_13.Thm_UnitaryProducts_PaperProof_Spin_step_phase_quadratic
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
open Real Set Filter Asymptotics Complex Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution {ω : ℝ} (hω : 0 < ω) (hω2 : ω < 2 * π) :
    ∃ C > 0, ∃ δ > 0, ∀ θ : ℝ, |θ| < δ → ∀ T : ℕ, 0 < T →
      |stepPhase ω (θ / (2 * T)) - ω / 2| ≤ C * θ ^ 2 / (T : ℝ) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := (step_phase_quadratic hω hω2).exists_pos
  obtain ⟨δ, hδ, hlocal⟩ := Metric.eventually_nhds_iff.mp hbound.bound
  refine ⟨C / 4, by positivity, 2 * δ, by positivity, ?_⟩
  intro θ hθ T hT
  have ht : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have ht0 : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsmall : dist (θ / (2 * T)) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (by positivity : 0 < 2 * (T : ℝ))]
    apply (div_lt_iff₀ (by positivity)).mpr
    exact hθ.trans_le (by
      have hscaled := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2 * δ by positivity)
      linarith only [hscaled])
  have hb := hlocal hsmall
  simp only [Real.norm_eq_abs, abs_pow, sq_abs] at hb
  convert hb using 1
  field_simp
  ring
end UnitaryProducts.PaperProof.Spin
