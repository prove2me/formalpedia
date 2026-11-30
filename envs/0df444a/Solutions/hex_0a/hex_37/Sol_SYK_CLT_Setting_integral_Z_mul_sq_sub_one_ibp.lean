-- Prove2me | solution 1 for SYK.CLT.Setting.integral_Z_mul_sq_sub_one_ibp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:42:16.396172+00:00
-- url     : https://prove2.me/submissions/be2334e0-0aba-4376-93cf-700dbe5b89e8

module
public import Definitions.hex_e0.hex_30.Def_SYK_Analysis_Matrix_TraceExpDerivatives
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_d9.hex_2b.Def_SYK_CLT_Chaos_PartitionDerivatives
public import Theorems.hex_c9.hex_20.Thm_SYK_CLT_Setting_disorderMatrix_apply
public import Theorems.hex_2e.hex_14.Thm_SYK_CLT_Setting_Z_eq_traceExp
public import Theorems.hex_9a.hex_28.Thm_SYK_CLT_Setting_norm_traceExp_disorder
public import Theorems.hex_fd.hex_36.Thm_SYK_CLT_Setting_exists_Z_exp_bound_all_beta
public import Theorems.hex_a1.hex_69.Thm_SYK_CLT_Setting_Z_contDiff_pi
public import Theorems.hex_99.hex_e1.Thm_SYK_CLT_Setting_coordDeriv_Z_eq
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_a1.hex_cb.Thm_SYK_CLT_Setting_Z_ge_one
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
public import Theorems.hex_a1.hex_d6.Thm_SYK_GaussianChaos_creation_ibp_of_expProductBounds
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
private theorem Setting.Z_coord_exp_bounds {q : ℕ} (S : Setting q) (β : ℝ) (n : ℕ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧
      (∀ g : InteractionIndex (S.N n) q → ℝ,
        |S.Z β n (WithLp.toLp 2 g)| ≤ C * Real.exp (c * ‖WithLp.toLp 2 g‖)) ∧
      (∀ (I : InteractionIndex (S.N n) q) (g : InteractionIndex (S.N n) q → ℝ),
        |coordDeriv I (fun x => S.Z β n (WithLp.toLp 2 x)) g| ≤
          C * Real.exp (c * ‖WithLp.toLp 2 g‖)) := by
  obtain ⟨c, hc, hb⟩ := S.exists_Z_exp_bound_all_beta n
  let K := |β| * ‖S.disorderMatrix n‖
  have hK : 0 ≤ K := by positivity
  have hZ (g : InteractionIndex (S.N n) q → ℝ) :
      |S.Z β n (WithLp.toLp 2 g)| ≤ Real.exp ((c * |β|) * ‖WithLp.toLp 2 g‖) := by
    rw [abs_of_nonneg (le_trans (by norm_num) (S.Z_ge_one β n _))]
    exact hb β _
  refine ⟨K + 1, c * |β|, by positivity, by positivity, ?_, ?_⟩
  · intro g
    exact (hZ g).trans (le_mul_of_one_le_left (Real.exp_nonneg _) (by linarith))
  · intro I g
    rw [S.coordDeriv_Z_eq]
    have hv : ‖S.disorderMatrix n (PiLp.single 2 I 1)‖ ≤ ‖S.disorderMatrix n‖ := by
      simpa using (S.disorderMatrix n).le_opNorm (PiLp.single 2 I 1)
    calc
      _ ≤ |β| * ‖S.disorderMatrix n (PiLp.single 2 I 1)‖ * S.Z β n (WithLp.toLp 2 g) :=
        S.norm_fderiv_Z_le β n _ _
      _ ≤ K * Real.exp ((c * |β|) * ‖WithLp.toLp 2 g‖) := by
        dsimp [K]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hv (abs_nonneg β))
          (hb β _) (le_trans (by norm_num) (S.Z_ge_one β n _)) (by positivity)
      _ ≤ (K + 1) * Real.exp ((c * |β|) * ‖WithLp.toLp 2 g‖) := by gcongr; linarith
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
theorem _root_.solution {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) (I : InteractionIndex (S.N n) q) :
    (∫ g : InteractionIndex (S.N n) q → ℝ,
      S.Z β n (WithLp.toLp 2 g) * (g I ^ 2 - 1)
        ∂gaussianCouplings (InteractionIndex (S.N n) q)) =
    ∫ g : InteractionIndex (S.N n) q → ℝ,
      g I * coordDeriv I (fun x => S.Z β n (WithLp.toLp 2 x)) g
        ∂gaussianCouplings (InteractionIndex (S.N n) q) := by
  let F := fun g : InteractionIndex (S.N n) q → ℝ => S.Z β n (WithLp.toLp 2 g)
  obtain ⟨C, c, hC, hc, hF, hd⟩ := S.Z_coord_exp_bounds β n
  have hcoord : coordDeriv I (fun g : InteractionIndex (S.N n) q → ℝ => g I) =
      fun _ => 1 := by
    funext g
    simp [coordDeriv]
  have hnorm (g : InteractionIndex (S.N n) q → ℝ) :
      |g I| ≤ Real.exp ‖WithLp.toLp 2 g‖ :=
    (PiLp.norm_apply_le (WithLp.toLp 2 g) I).trans
      (by linarith [Real.add_one_le_exp ‖WithLp.toLp 2 g‖])
  have hprod (g : InteractionIndex (S.N n) q → ℝ) (x : ℝ)
      (hx : |x| ≤ C * Real.exp (c * ‖WithLp.toLp 2 g‖)) :
      |g I * x| ≤ C * Real.exp ((c + 1) * ‖WithLp.toLp 2 g‖) := by
    rw [abs_mul]
    calc
      _ ≤ Real.exp ‖WithLp.toLp 2 g‖ * (C * Real.exp (c * ‖WithLp.toLp 2 g‖)) :=
        mul_le_mul (hnorm g) hx (abs_nonneg _) (Real.exp_nonneg _)
      _ = _ := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have h := creation_ibp_of_expProductBounds I
    (fun g : InteractionIndex (S.N n) q → ℝ => g I) F
    (by fun_prop) ((S.Z_contDiff_pi β n).of_le (by simp)) C (c + 1)
    (by positivity) hC (fun g => hprod g _ (hF g))
    (fun g => by
      rw [hcoord, one_mul]
      exact (hF g).trans (by gcongr; linarith))
    (fun g => hprod g _ (hd I g))
  have heq : (fun g : InteractionIndex (S.N n) q → ℝ =>
      creation I (fun x => x I) g * F g) =
      fun g => F g * (g I ^ 2 - 1) := by
    funext g
    simp only [creation, hcoord]
    ring
  rw [heq] at h
  exact h
end Setting
end SYK.CLT
