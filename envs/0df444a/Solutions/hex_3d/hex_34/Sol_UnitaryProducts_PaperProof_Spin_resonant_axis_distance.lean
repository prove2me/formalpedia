-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.resonant_axis_distance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:29:22.66712+00:00
-- url     : https://prove2.me/submissions/c82861fa-d9ee-44d8-9fa9-9399f9aed241

module
public import Definitions.hex_35.hex_68.Def_UnitaryProducts_PaperProof_SpinRemainders
public import Definitions.hex_2f.hex_d3.Def_UnitaryProducts_PaperProof_SpinUniform
public import Theorems.hex_68.hex_40.Thm_UnitaryProducts_PaperProof_Spin_odd_frozen_rotation_factor
public import Theorems.hex_3a.hex_90.Thm_UnitaryProducts_evol_zero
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
theorem _root_.solution (α β ω : ℝ) {T : ℕ} (m : ℕ)
    (hodd : (T : ℝ) * ω = (2 * m + 1) * π) :
    ‖evol (angleAxis α) ((T : ℝ) * (ω / 2)) -
      evol (angleAxis β) ((T : ℝ) * (ω / 2))‖ = ‖angleAxis α - angleAxis β‖ := by
  have ht : (T : ℝ) * (ω / 2) = π * (2 * m + 1) / 2 + 0 := by linarith
  have hα := odd_frozen_rotation_factor α 0 m
  have hβ := odd_frozen_rotation_factor β 0 m
  simp only [evol_zero, mul_one] at hα hβ
  rw [ht]
  change ‖evol (xz (Real.cos α) (-Real.sin α)) _ -
    evol (xz (Real.cos β) (-Real.sin β)) _‖ = _
  rw [hα, hβ, ← smul_sub, norm_smul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
  rfl
end UnitaryProducts.PaperProof.Spin
