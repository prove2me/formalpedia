-- Prove2me | solution 1 for SYK.CLT.Setting.varianceZ_pos_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:14:05.582095+00:00
-- url     : https://prove2.me/submissions/7d77090a-a235-4db7-aa65-7815f2c22944

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_d2.hex_2f.Def_SYK_CLT_Limit_FiniteVariancePositivity
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_c2.hex_65.Thm_SYK_CLT_Setting_partition_moments
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_55.hex_78.Thm_SYK_CLT_realPartitionFunction_continuous
public import Theorems.hex_f8.hex_32.Thm_SYK_CLT_realPartitionFunction_single_gt_one
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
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
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedHamiltonian_zero
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero
attribute [local simp] SYK.standardGaussianMeasure_eq_onEuclidean



set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open scoped Topology
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ} (S : Setting q)
    (β : ℝ) (hβ : β ≠ 0) (n : ℕ) : 0 < S.varianceZ β n := by
  have hzero : S.Z β n 0 = 1 :=
    realPartitionFunction_zero_coupling (S.params n) (S.majorana n) β
  have hs : Nonempty (InteractionIndex (S.N n) q) := by
    have hcard : 0 < Fintype.card (InteractionIndex (S.N n) q) := by
      simpa [InteractionIndex] using Nat.choose_pos (S.q_le_N n)
    exact Fintype.card_pos_iff.mp hcard
  obtain ⟨s⟩ := hs
  have hsingle : 1 < S.Z β n (WithLp.toLp 2 (Pi.single s (1 : ℝ))) :=
    realPartitionFunction_single_gt_one (S.params n) (S.majorana n) β hβ s
  by_contra hpos
  have hvar : S.varianceZ β n = 0 :=
    le_antisymm (not_lt.mp hpos) (variance_nonneg _ _)
  have hae := ae_eq_integral_of_variance_eq_zero
    (S.partition_moments β n).1 hvar
  have hconst : S.Z β n = fun _ => S.meanZ β n := by
    exact Measure.eq_of_ae_eq (μ := standardGaussianMeasure (S.N n) q) hae
      (realPartitionFunction_continuous (S.params n) (S.majorana n) β)
      continuous_const
  have h0 := congrFun hconst 0
  have h1 := congrFun hconst (WithLp.toLp 2 (Pi.single s (1 : ℝ)))
  rw [hzero] at h0
  rw [h1] at hsingle
  linarith
end Setting
end SYK.CLT
