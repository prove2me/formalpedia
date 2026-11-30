-- Prove2me | solution 1 for SYK.CLT.Setting.partialMulti_Z_exp_growth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:43:02.117344+00:00
-- url     : https://prove2.me/submissions/5af6cc72-24e7-479c-83cb-b6ed7b9d72b0

module
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_d9.hex_2b.Def_SYK_CLT_Chaos_PartitionDerivatives
public import Definitions.hex_e1.hex_1d.Def_SYK_CLT_Chaos_PartitionHigherDerivatives
public import Theorems.hex_35.hex_8c.Thm_SYK_CLT_Setting_abs_partialMulti_Z_le
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_fd.hex_36.Thm_SYK_CLT_Setting_exists_Z_exp_bound_all_beta
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
public import Theorems.hex_16.hex_28.Thm_SYK_MatrixAnalysis_normalizedTraceCLM_apply
public import Theorems.hex_6d.hex_75.Thm_SYK_MatrixAnalysis_normalizedTrace_one
public import Theorems.hex_4b.hex_5d.Thm_SYK_couplingScale_nonneg
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_c4.hex_2e.Thm_SYK_normalizedHamiltonian_zero
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
public import Theorems.hex_5d.hex_7b.Thm_SYK_standardGaussianMeasure_eq_onEuclidean
attribute [local simp] SYK.CLT.Setting.Y_zero
attribute [local simp] SYK.CLT.Setting.logFluctuation_zero
attribute [local simp] SYK.CLT.Setting.meanLogZ_zero
attribute [local simp] SYK.CLT.Setting.meanZ_zero
attribute [local simp] SYK.CLT.Setting.relativeFluctuation_zero
attribute [local simp] SYK.CLT.Setting.varianceZ_zero
attribute [local simp] SYK.CLT.partitionFunction_zero
attribute [local simp] SYK.CLT.realPartitionFunction_zero
attribute [local simp] SYK.CLT.realPartitionFunction_zero_coupling
attribute [local simp] SYK.MatrixAnalysis.normalizedTraceCLM_apply
attribute [local simp] SYK.MatrixAnalysis.normalizedTrace_one
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedHamiltonian_zero
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero
attribute [local simp] SYK.standardGaussianMeasure_eq_onEuclidean



set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) (α : InteractionIndex (S.N n) q → ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : InteractionIndex (S.N n) q → ℝ,
      |partialMulti α
          (fun x => S.Z β n (WithLp.toLp 2 x)) g| ≤
        C * Real.exp (C * ‖WithLp.toLp 2 g‖) := by
  obtain ⟨c, hc, hZ⟩ := S.exists_Z_exp_bound_all_beta n
  let A := (|β| * couplingScale (S.params n)) ^ (∑ I, α I)
  let cβ := c * |β|
  let C := A + cβ + 1
  have hA : 0 ≤ A := pow_nonneg
    (mul_nonneg (abs_nonneg β) (couplingScale_nonneg (S.params n))) _
  have hcβ : 0 ≤ cβ := mul_nonneg hc (abs_nonneg β)
  refine ⟨C, by dsimp [C]; linarith, fun g => ?_⟩
  calc
    _ ≤ A * S.Z β n (WithLp.toLp 2 g) := S.abs_partialMulti_Z_le β n α g
    _ ≤ A * Real.exp (cβ * ‖WithLp.toLp 2 g‖) := by
      apply mul_le_mul_of_nonneg_left _ hA
      simpa only [cβ, mul_assoc] using hZ β (WithLp.toLp 2 g)
    _ ≤ C * Real.exp (C * ‖WithLp.toLp 2 g‖) := by
      apply mul_le_mul (by dsimp [C]; linarith)
        (Real.exp_le_exp.mpr (by
          apply mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _)))
        (Real.exp_nonneg _) (by dsimp [C]; linarith)
end Setting
end SYK.CLT
