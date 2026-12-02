-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.precessing_spin_pi_optimal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:42:47.757313+00:00
-- url     : https://prove2.me/submissions/66fe6a1e-9681-4b6e-8ecd-4baf37b1b23a

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_17.hex_6c.Thm_UnitaryProducts_PaperProof_Spin_odd_limit_factored
public import Theorems.hex_42.hex_6e.Thm_UnitaryProducts_PaperProof_Spin_odd_error_limit
public import Theorems.hex_76.hex_ac.Thm_UnitaryProducts_PaperProof_Spin_familySlope_norm
public import Theorems.hex_cd.hex_73.Thm_UnitaryProducts_PaperProof_linear_coefficient_le_of_quadratic_error
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory Asymptotics
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution {c K : ℝ}
    (hcomparison : ∀ (T : ℕ), 0 < T → ∀ θ : ℝ,
      (T : ℝ) * ‖frameError π θ T‖ ≤
        c * (‖familySlope π θ 0‖ + ‖familySlope π θ 1‖) + K * θ ^ 2) :
    1 / (2 * π) - 1 / π ^ 2 ≤ c := by
  let a := 1 / (2 * π) - 1 / π ^ 2
  have hlinear (θ : ℝ) : a * (π * |θ|) ≤ c * π * |θ| + K * θ ^ 2 := by
    have hlimit := le_of_tendsto (odd_error_limit θ)
      (Eventually.of_forall (fun k : ℕ ↦ hcomparison (2 * k + 1) (by omega) θ))
    rw [familySlope_norm pi_pos.le, familySlope_norm pi_pos.le,
      show π * |θ| / 2 + π * |θ| / 2 = π * |θ| by ring,
      odd_limit_factored] at hlimit
    have hnonneg : 0 ≤ a * (π * |θ|) := by
      have he : a * (π * |θ|) = (π - 2) * |θ| / (2 * π) := by
        dsimp [a]
        field_simp
      rw [he]
      exact div_nonneg (mul_nonneg (by linarith [pi_gt_three]) (abs_nonneg _))
        (by positivity)
    have hroot : 1 ≤ Real.sqrt (1 + θ ^ 2 / (4 * (π - 2) ^ 2)) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
        (show (1 : ℝ) ≤ 1 + θ ^ 2 / (4 * (π - 2) ^ 2) from
          le_add_of_nonneg_right (by positivity))
    calc
      a * (π * |θ|) ≤ a * (π * |θ|) *
          Real.sqrt (1 + θ ^ 2 / (4 * (π - 2) ^ 2)) := le_mul_of_one_le_right hnonneg hroot
      _ ≤ c * π * |θ| + K * θ ^ 2 := by simpa only [mul_assoc] using hlimit
  apply linear_coefficient_le_of_quadratic_error (E := fun θ ↦ a * (π * |θ|)) pi_pos
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    have hne : θ ≠ 0 := hθ
    dsimp [a]
    field_simp [pi_ne_zero, abs_ne_zero.mpr hne]
  · exact Eventually.of_forall hlinear
end UnitaryProducts.PaperProof.Spin
