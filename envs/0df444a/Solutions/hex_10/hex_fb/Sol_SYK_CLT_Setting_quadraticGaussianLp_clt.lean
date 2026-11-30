-- Prove2me | solution 1 for SYK.CLT.Setting.quadraticGaussianLp_clt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:38:53.555951+00:00
-- url     : https://prove2.me/submissions/adffa365-44a7-4e62-a47a-4c4a547ed3f6

module
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Definitions.hex_9a.hex_f0.Def_SYK_CLT_Chaos_HigherChaosRemainder
public import Definitions.hex_12.hex_3d.Def_SYK_CLT_Quadratic_GaussianQuadraticObservable
public import Definitions.hex_c2.hex_52.Def_SYK_CLT_Chaos_SecondChaos
public import Definitions.hex_69.hex_93.Def_SYK_CLT_Chaos_SecondChaosAsymptotic
public import Definitions.hex_39.hex_ef.Def_SYK_CLT_Chaos_ZeroChaos
public import Definitions.hex_66.hex_4e.Def_SYK_CLT_Quadratic_GaussianQuadraticCLT
public import Definitions.hex_07.hex_23.Def_SYK_Probability_DistributionTransfer
public import Definitions.hex_ea.hex_79.Def_SYK_CLT_Limit_QuadraticBridge
public import Theorems.hex_ec.hex_3d.Thm_SYK_CLT_quadraticGaussianLp_ae
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_ae.hex_f5.Thm_SYK_CLT_Setting_normalizedQuadraticSum_clt
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_dc.hex_a4.Thm_SYK_CLT_normalizedQuadraticSum_law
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



set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology InnerProductSpace
open SYK.GaussianChaos SYK.Probability
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ} (S : Setting q) :
    TendstoInDistribution
      (fun n => (quadraticGaussianLp (InteractionIndex (S.N n) q) :
        (InteractionIndex (S.N n) q → ℝ) → ℝ))
      atTop (fun x : ℝ => x)
      (fun n => gaussianCouplings (InteractionIndex (S.N n) q))
      (gaussianReal 0 1) where
  forall_aemeasurable n := (Lp.aestronglyMeasurable _).aemeasurable
  tendsto := by
    have h := S.normalizedQuadraticSum_clt.tendsto
    have heq (n : ℕ) :
        (gaussianCouplings (InteractionIndex (S.N n) q)).map
          (quadraticGaussianLp (InteractionIndex (S.N n) q) :
            (InteractionIndex (S.N n) q → ℝ) → ℝ) =
        (standardGaussianMeasure (S.N n) q).map
          (normalizedQuadraticSum (S.N n) q) := by
      rw [Measure.map_congr (quadraticGaussianLp_ae (ι := InteractionIndex (S.N n) q))]
      exact (normalizedQuadraticSum_law (S.N n) q).symm
    simpa only [heq] using h
end Setting
end SYK.CLT
