-- Prove2me | solution 1 for SYK.CLT.Setting.meanZ_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:42:14.974354+00:00
-- url     : https://prove2.me/submissions/29767c8b-7196-49d4-b4c5-17688058fbd2

module
public import Definitions.hex_e0.hex_30.Def_SYK_Analysis_Matrix_TraceExpDerivatives
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_d9.hex_2b.Def_SYK_CLT_Chaos_PartitionDerivatives
public import Theorems.hex_c9.hex_20.Thm_SYK_CLT_Setting_disorderMatrix_apply
public import Theorems.hex_2e.hex_14.Thm_SYK_CLT_Setting_Z_eq_traceExp
public import Theorems.hex_fb.hex_02.Thm_SYK_CLT_Setting_Z_contDiff_couplings
public import Theorems.hex_3c.hex_25.Thm_SYK_CLT_Setting_Z_smul
public import Theorems.hex_9a.hex_28.Thm_SYK_CLT_Setting_norm_traceExp_disorder
public import Theorems.hex_10.hex_4f.Thm_SYK_CLT_Setting_Z_hasDerivAt_beta
public import Theorems.hex_fd.hex_36.Thm_SYK_CLT_Setting_exists_Z_exp_bound_all_beta
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_a1.hex_cb.Thm_SYK_CLT_Setting_Z_ge_one
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_c2.hex_65.Thm_SYK_CLT_Setting_partition_moments
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
public import Theorems.hex_a7.hex_d5.Thm_SYK_GaussianConcentration_integrable_exp_mul_norm
public import Theorems.hex_7e.hex_34.Thm_SYK_MatrixAnalysis_contDiff_traceExp
public import Theorems.hex_ad.hex_44.Thm_SYK_MatrixAnalysis_iterDirectionalFDeriv_traceExp_bound
public import Theorems.hex_16.hex_28.Thm_SYK_MatrixAnalysis_normalizedTraceCLM_apply
public import Theorems.hex_6d.hex_75.Thm_SYK_MatrixAnalysis_normalizedTrace_one
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_9d.hex_73.Thm_SYK_normalizedHamiltonian_self_adjoint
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
open MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator
open SYK.GaussianChaos
namespace SYK.CLT
private theorem Setting.norm_fderiv_Z_le {q : ℕ} (S : Setting q) (β : ℝ) (n : ℕ)
    (g v : CouplingSpace (S.N n) q) :
    ‖fderiv ℝ (S.Z β n) g v‖ ≤
      |β| * ‖S.disorderMatrix n v‖ * S.Z β n g := by
  let T : Matrix (S.d n) (S.d n) ℂ → ℂ := MatrixAnalysis.traceExp
  let L := (-β) • S.disorderMatrix n
  have ht : ContDiff ℝ ⊤ T := MatrixAnalysis.contDiff_traceExp
  have h := Complex.reCLM.hasFDerivAt.comp g
    ((ht.differentiable (by simp) (L g)).hasFDerivAt.comp g L.hasFDerivAt)
  have heq : (fun x => (T (L x)).re) = S.Z β n := by
    funext x
    exact (S.Z_eq_traceExp β n x).symm
  change HasFDerivAt (fun x => (T (L x)).re) _ g at h
  rw [heq] at h
  rw [h.fderiv]
  change ‖(fderiv ℝ T (L g) (L v)).re‖ ≤ _
  have hA : (L g).IsHermitian := by
    change star ((-β) • S.disorderMatrix n g) = (-β) • S.disorderMatrix n g
    simp [Setting.disorderMatrix_apply]
    exact congrArg (β • ·) (normalizedHamiltonian_self_adjoint (S.params n) (S.majorana n) g)
  have hb := MatrixAnalysis.iterDirectionalFDeriv_traceExp_bound
    (L g) hA [L v]
  simp only [MatrixAnalysis.DirectionalDerivative.iterDirectionalFDeriv,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hb
  calc
    _ ≤ ‖fderiv ℝ T (L g) (L v)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖L v‖ * ‖T (L g)‖ := hb
    _ = _ := by
      change ‖(-β) • S.disorderMatrix n v‖ *
        ‖MatrixAnalysis.traceExp ((-β) • S.disorderMatrix n g)‖ = _
      rw [S.norm_traceExp_disorder, norm_smul]
      simp
private theorem Setting.Z_contDiff_beta {q : ℕ} (S : Setting q) (n : ℕ)
    (g : CouplingSpace (S.N n) q) : ContDiff ℝ ⊤ (fun β => S.Z β n g) := by
  have hg : ContDiff ℝ ⊤ (fun b : ℝ => b • g) := contDiff_id.smul contDiff_const
  have h := (S.Z_contDiff_couplings 1 n).comp hg
  simpa only [Function.comp_def, S.Z_smul, mul_one] using h
private theorem Setting.norm_deriv_Z_beta_le {q : ℕ} (S : Setting q) (β : ℝ) (n : ℕ)
    (g : CouplingSpace (S.N n) q) :
    ‖deriv (fun b => S.Z b n g) β‖ ≤ ‖S.disorderMatrix n g‖ * S.Z β n g := by
  rw [(S.Z_hasDerivAt_beta β n g).deriv]
  simpa only [abs_one, one_mul, S.Z_smul, mul_one] using
    S.norm_fderiv_Z_le 1 n (β • g) g
private theorem Setting.continuous_deriv_Z_beta {q : ℕ} (S : Setting q) (β : ℝ) (n : ℕ) :
    Continuous (fun g : CouplingSpace (S.N n) q => deriv (fun b => S.Z b n g) β) := by
  have hg : Continuous (fun g : CouplingSpace (S.N n) q => β • g) :=
    continuous_id.const_smul β
  have h := ((S.Z_contDiff_couplings 1 n).continuous_fderiv (by simp)).comp hg
  have h' := h.clm_apply continuous_id
  have heq : (fun g : CouplingSpace (S.N n) q => deriv (fun b => S.Z b n g) β) =
      fun g => fderiv ℝ (S.Z 1 n) (β • g) g := by
    funext g
    exact (S.Z_hasDerivAt_beta β n g).deriv
  rw [heq]
  exact h'
end SYK.CLT
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ} (S : Setting q) (β : ℝ) (n : ℕ) :
    HasDerivAt (fun b => S.meanZ b n)
      (∫ g, deriv (fun b => S.Z b n g) β ∂standardGaussianMeasure (S.N n) q) β := by
  obtain ⟨C, hC, hb⟩ := S.exists_Z_exp_bound_all_beta n
  let K := ‖S.disorderMatrix n‖
  let c := C * (|β| + 1) + 1
  have hbound (g : CouplingSpace (S.N n) q) (b : ℝ) (hb' : b ∈ Metric.ball β 1) :
      ‖deriv (fun t => S.Z t n g) b‖ ≤ K * Real.exp (c * ‖g‖) := by
    have hab : |b| ≤ |β| + 1 := by
      have hd : |b - β| < 1 := by simpa [Real.dist_eq] using hb'
      have ha := abs_add_le (b - β) β
      rw [sub_add_cancel] at ha
      linarith
    have hnorm : ‖g‖ ≤ Real.exp ‖g‖ := by linarith [Real.add_one_le_exp ‖g‖]
    calc
      _ ≤ ‖S.disorderMatrix n g‖ * S.Z b n g := S.norm_deriv_Z_beta_le b n g
      _ ≤ (K * ‖g‖) * Real.exp (C * (|β| + 1) * ‖g‖) := by
        apply mul_le_mul ((S.disorderMatrix n).le_opNorm g)
          ((hb b g).trans (Real.exp_le_exp.mpr (by gcongr)))
          (by linarith [S.Z_ge_one b n g]) (by positivity)
      _ ≤ (K * Real.exp ‖g‖) * Real.exp (C * (|β| + 1) * ‖g‖) := by gcongr
      _ = K * Real.exp (c * ‖g‖) := by rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [c]; ring
  have hi : Integrable (fun g : CouplingSpace (S.N n) q => K * Real.exp (c * ‖g‖))
      (standardGaussianMeasure (S.N n) q) :=
    (GaussianConcentration.integrable_exp_mul_norm c).const_mul K
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun b g => S.Z b n g) (F' := fun b g => deriv (fun t => S.Z t n g) b)
    (Metric.ball_mem_nhds β (by norm_num : (0 : ℝ) < 1))
    (Filter.Eventually.of_forall fun b =>
      (S.Z_contDiff_couplings b n).continuous.aestronglyMeasurable)
    ((S.partition_moments β n).1.integrable (by norm_num))
    (S.continuous_deriv_Z_beta β n).aestronglyMeasurable
    (Filter.Eventually.of_forall hbound) hi
    (Filter.Eventually.of_forall fun g b _ =>
      ((S.Z_contDiff_beta n g).differentiable (by simp) b).hasDerivAt)
  exact h.2
end Setting
end SYK.CLT
