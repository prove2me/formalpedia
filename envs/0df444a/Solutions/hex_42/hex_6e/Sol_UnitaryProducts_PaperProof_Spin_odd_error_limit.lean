-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.odd_error_limit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:31:16.439942+00:00
-- url     : https://prove2.me/submissions/b08e4a02-ad2b-4fbe-bdc4-fea007994cb5

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_a8.hex_df.Thm_UnitaryProducts_PaperProof_Spin_phase_defect_limit
public import Theorems.hex_96.hex_89.Thm_UnitaryProducts_PaperProof_Spin_phase_defect_tendsto_zero
public import Theorems.hex_f9.hex_d7.Thm_UnitaryProducts_PaperProof_Spin_scaled_sin_limit
public import Theorems.hex_fd.hex_d3.Thm_UnitaryProducts_PaperProof_Spin_odd_error_geometric
public import Theorems.hex_6d.hex_2a.Thm_UnitaryProducts_PaperProof_Spin_odd_axis_norm_limit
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
theorem _root_.solution (θ : ℝ) :
    Tendsto (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ) * ‖frameError π θ (2 * k + 1)‖)
      atTop (𝓝 (Real.sqrt ((θ ^ 2 / (4 * π)) ^ 2 + (θ / 2 - θ / π) ^ 2))) := by
  let ζ := fun n : ℕ ↦ Real.sqrt (π ^ 2 * (n : ℝ) ^ 2 + θ ^ 2) / 2 - π * n / 2
  let A := fun n : ℕ ↦ xz (Real.cos (θ / (2 * n))) (-Real.sin (θ / (2 * n))) -
    (Real.cos (ζ n) : ℂ) • xz (Real.cos (Real.arctan (θ / (π * n))))
      (-Real.sin (Real.arctan (θ / (π * n))))
  have hs := scaled_sin_limit (phase_defect_tendsto_zero pi_pos θ) (phase_defect_limit pi_pos θ)
  have ha := odd_axis_norm_limit θ
  have hh := ((ha.pow 2).add (hs.pow 2)).sqrt
  have he : ((π - 2) * |θ| / (2 * π)) ^ 2 + (θ ^ 2 / (4 * π)) ^ 2 =
      (θ ^ 2 / (4 * π)) ^ 2 + (θ / 2 - θ / π) ^ 2 := by
    rw [div_pow, mul_pow, sq_abs]
    field_simp
    ring
  rw [he] at hh
  have hodd : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ show id k ≤ 2 * k + 1 by dsimp; omega) tendsto_id
  apply (hh.comp hodd).congr'
  apply Eventually.of_forall
  intro k
  change Real.sqrt ((((2 * k + 1 : ℕ) : ℝ) * ‖A (2 * k + 1)‖) ^ 2 +
    (((2 * k + 1 : ℕ) : ℝ) * Real.sin (ζ (2 * k + 1))) ^ 2) = _
  rw [show (((2 * k + 1 : ℕ) : ℝ) * ‖A (2 * k + 1)‖) ^ 2 +
      (((2 * k + 1 : ℕ) : ℝ) * Real.sin (ζ (2 * k + 1))) ^ 2 =
      ((2 * k + 1 : ℕ) : ℝ) ^ 2 *
        (‖A (2 * k + 1)‖ ^ 2 + Real.sin (ζ (2 * k + 1)) ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  exact congrArg (fun r : ℝ ↦ ((2 * k + 1 : ℕ) : ℝ) * r)
    (odd_error_geometric θ k).2.symm
end UnitaryProducts.PaperProof.Spin
