-- Prove2me | solution 1 for SYK.CLT.Setting.scaled_higherChaosRemainderLp_norm_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:14:43.197403+00:00
-- url     : https://prove2.me/submissions/9631f48e-9429-4a0a-8509-73eef1ee200a

module
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_24.hex_ac.Def_SYK_CLT_Chaos_HigherChaosProjection
public import Definitions.hex_1e.hex_cf.Def_SYK_Probability_GaussianChaos_PolynomialDensity
public import Definitions.hex_9a.hex_f0.Def_SYK_CLT_Chaos_HigherChaosRemainder
public import Theorems.hex_0b.hex_36.Thm_SYK_CLT_Setting_higherChaosRemainderLp_isLittleO
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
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


section
public section
open MeasureTheory Filter Asymptotics
open scoped Topology InnerProductSpace
open SYK.GaussianChaos
namespace SYK.CLT
private theorem fluctuationScale_sq_eq_inverse_rpow {q : ℕ}
    (S : Setting q) (n : ℕ) :
    S.fluctuationScale n ^ 2 =
      ((S.N n : ℝ) ^ (2 - (q : ℝ)))⁻¹ := by
  have hN : (0 : ℝ) < (S.N n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 4) (S.q_ge_four.trans (S.q_le_N n))
  have he : (q / 2 - 1) * 2 = q - 2 := by
    obtain ⟨k, hk⟩ := S.q_even
    omega
  have hcast : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by
    rw [Nat.cast_sub (le_trans (by decide : 2 ≤ 4) S.q_ge_four)]
    norm_num
  calc
    S.fluctuationScale n ^ 2 =
        (S.N n : ℝ) ^ ((q / 2 - 1) * 2) := by
      rw [Setting.fluctuationScale, pow_mul]
    _ = (S.N n : ℝ) ^ (q - 2) := by rw [he]
    _ = ((S.N n : ℝ) ^ (2 - (q : ℝ)))⁻¹ := by
      rw [← Real.rpow_natCast, hcast,
        show 2 - (q : ℝ) = -((q : ℝ) - 2) by ring,
        Real.rpow_neg hN.le]
      simp
end SYK.CLT
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Asymptotics
open scoped Topology InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ}
    (S : Setting q) :
    ∃ βq : ℝ, 0 < βq ∧ ∀ β : ℝ, |β| < βq →
      Tendsto (fun n => ‖S.fluctuationScale n • S.higherChaosRemainderLp β n‖)
        atTop (𝓝 0) := by
  obtain ⟨βq, hβq, htail⟩ := S.higherChaosRemainderLp_isLittleO
  refine ⟨βq, hβq, ?_⟩
  intro β hβ
  have hratio := (htail β hβ).tendsto_div_nhds_zero
  have heq (n : ℕ) :
      ‖S.fluctuationScale n • S.higherChaosRemainderLp β n‖ ^ 2 =
        ‖S.higherChaosRemainderLp β n‖ ^ 2 /
          (S.N n : ℝ) ^ (2 - (q : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg]
    · rw [mul_pow, fluctuationScale_sq_eq_inverse_rpow S n]
      ring
    · unfold Setting.fluctuationScale
      positivity
  have hsq : Tendsto (fun n =>
      ‖S.fluctuationScale n • S.higherChaosRemainderLp β n‖ ^ 2)
      atTop (𝓝 0) := by
    simpa only [heq] using hratio
  have hsqrt := hsq.sqrt
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
end Setting
end SYK.CLT
