-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.odd_limit_factored
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:47:27.631952+00:00
-- url     : https://prove2.me/submissions/6930ac93-2828-423d-9c61-5c54aa1fc794

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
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
    Real.sqrt ((θ ^ 2 / (4 * π)) ^ 2 + (θ / 2 - θ / π) ^ 2) =
      (1 / (2 * π) - 1 / π ^ 2) * (π * |θ|) *
        Real.sqrt (1 + θ ^ 2 / (4 * (π - 2) ^ 2)) := by
  have hp : 0 < π - 2 := by linarith [pi_gt_three]
  have hc : (1 / (2 * π) - 1 / π ^ 2) * (π * |θ|) =
      (π - 2) * |θ| / (2 * π) := by field_simp
  rw [hc]
  have ha : 0 ≤ (π - 2) * |θ| / (2 * π) := by positivity
  have hx : 0 ≤ 1 + θ ^ 2 / (4 * (π - 2) ^ 2) := by positivity
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg ha (Real.sqrt_nonneg _))).mp
  rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hx]
  simp only [div_pow, mul_pow, sq_abs]
  field_simp
  ring
end UnitaryProducts.PaperProof.Spin
