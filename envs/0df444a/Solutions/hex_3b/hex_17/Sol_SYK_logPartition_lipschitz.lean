-- Prove2me | solution 1 for SYK.logPartition_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:12:47.914757+00:00
-- url     : https://prove2.me/submissions/97a3ffb4-3185-48e5-a506-4069965aa5cb

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Mathlib.Probability.Moments.SubGaussian
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Analysis.Matrix.Order
public import Definitions.hex_6f.hex_d6.Def_SYK_Probability_GaussianConcentration_Lipschitz
public import Definitions.hex_d5.hex_5d.Def_SYK_SuperConcentration_MajoranaBound
public import Definitions.hex_76.hex_ec.Def_SYK_SuperConcentration_Main
public import Theorems.hex_fa.hex_9e.Thm_SYK_abs_beta_expectation_normHam_le
public import Theorems.hex_f3.hex_5a.Thm_SYK_logPartition_line_deriv_eq
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_9d.hex_73.Thm_SYK_normalizedHamiltonian_self_adjoint
public import Theorems.hex_c4.hex_2e.Thm_SYK_normalizedHamiltonian_zero
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
public import Theorems.hex_5d.hex_7b.Thm_SYK_standardGaussianMeasure_eq_onEuclidean
public import Theorems.hex_ef.hex_83.Thm_SYK_thermalDensity_isDensityMatrix
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedHamiltonian_zero
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero
attribute [local simp] SYK.standardGaussianMeasure_eq_onEuclidean



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped MatrixOrder
open scoped Matrix.Norms.Operator
open MeasureTheory
open ProbabilityTheory
open SYK
open GaussianConcentration
namespace SYK
theorem _root_.solution
    {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (P : Params) (β : NNReal) (M : MajoranaSystem P.N (Matrix d d ℂ)) :
    LipschitzWith (logPartitionLipschitzConstant P β)
      (logPartition P β M) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  set V : CouplingSpace P.N P.q := x - y
  set g : ℝ → ℝ := fun r => logPartition P β M (y + r • V)
  have hderiv (r : ℝ) :
      |deriv g r| ≤
        (|(β : ℝ)| / Real.sqrt (P.q : ℝ)) * ‖V‖ := by
    let ρ := thermalDensity β
      (normalizedHamiltonian P M (y + r • V))
    have hρ : IsDensityMatrix ρ :=
      thermalDensity_isDensityMatrix β
        (normalizedHamiltonian_self_adjoint P M _)
    have hbound := abs_beta_expectation_normHam_le P β M ρ hρ V
    have hderiv_eq :
        deriv g r =
          -(β : ℝ) * (expectation ρ (normalizedHamiltonian P M V)).re := by
      exact (logPartition_line_deriv_eq P β M y V r).deriv
    rw [hderiv_eq]
    simpa only [abs_mul, abs_neg] using hbound
  have hmvt : ∃ c ∈ Set.Ioo (0 : ℝ) 1, g 1 - g 0 = deriv g c := by
    have hslope := exists_deriv_eq_slope g zero_lt_one
    have hcontinuous : ContinuousOn g (Set.Icc 0 1) :=
      continuousOn_of_forall_continuousAt fun r _ =>
        (logPartition_line_deriv_eq P β M y V r).differentiableAt.continuousAt
    have hdifferentiable : DifferentiableOn ℝ g (Set.Ioo 0 1) :=
      fun r _ =>
        (logPartition_line_deriv_eq P β M y V r).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope_eq⟩ := hslope hcontinuous hdifferentiable
    refine ⟨c, hc, ?_⟩
    norm_num at hslope_eq
    linarith
  obtain ⟨c, _hc, hslope⟩ := hmvt
  have hends :
      g 1 = logPartition P β M x ∧
        g 0 = logPartition P β M y := by
    constructor <;> simp [g, V]
  have hconstant_nonneg :
      0 ≤ |(β : ℝ)| / Real.sqrt (P.q : ℝ) := by
    positivity
  rw [dist_eq_norm, Real.norm_eq_abs, ← hends.1, ← hends.2, hslope]
  rw [logPartitionLipschitzConstant, Real.coe_toNNReal _ hconstant_nonneg]
  refine le_trans (hderiv c) ?_
  rw [dist_eq_norm]
end SYK
