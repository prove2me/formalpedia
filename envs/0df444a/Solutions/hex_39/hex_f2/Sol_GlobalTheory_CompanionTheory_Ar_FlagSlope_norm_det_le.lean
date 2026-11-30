-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagSlope.norm_det_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:32:54.190331+00:00
-- url     : https://prove2.me/submissions/a4d65ced-b6fe-4f49-9272-17726f1e7860

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
import Definitions.hex_e9.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IntegralFlagEmbeddingCriterion
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagSlope
open Matrix InnerProductSpace
namespace GlobalTheory.CompanionTheory.Ar.FlagSlope
theorem _root_.solution {m : ℕ} (C : Matrix (Fin m) (Fin m) ℂ) (a : Fin m → ℝ) (ha : ∀ i, 0 < a i)
    (h : ∀ (i : Fin m) (c : Fin m → ℂ), (∀ k < i, ∑ j, c j * C k j = 0) →
      ‖∑ j, c j * C i j‖ ≤ a i * √(∑ j, ‖c j‖ ^ 2)) :
    ‖C.det‖ ≤ ∏ i, a i := by
  classical
  let f : Fin m → EuclideanSpace ℂ (Fin m) := fun i => WithLp.toLp 2 (C i)
  let w : Fin m → EuclideanSpace ℂ (Fin m) := gramSchmidt ℂ f
  have hinner : ∀ x y : EuclideanSpace ℂ (Fin m),
      inner ℂ x y = ∑ j, (starRingEnd ℂ) (x j) * y j := fun x y => by
    simp [PiLp.inner_apply, mul_comm]
  have hfj : ∀ i j, f i j = C i j := fun i j => rfl
  have hii : ∀ i, inner ℂ (w i) (f i) = ((‖w i‖ : ℂ)) ^ 2 := by
    intro i
    have hdef := gramSchmidt_def'' ℂ f i
    have h1 : inner ℂ (w i) (f i) = inner ℂ (w i) (w i) := by
      rw [hdef, inner_add_right, inner_sum, Finset.sum_eq_zero, add_zero]
      intro k hk
      rw [inner_smul_right, gramSchmidt_orthogonal ℂ f (Finset.mem_Iio.mp hk).ne', mul_zero]
    rw [h1, inner_self_eq_norm_sq_to_K]
    rfl
  have hw_le : ∀ i, ‖w i‖ ≤ a i := by
    intro i
    have hb := h i (fun j => (starRingEnd ℂ) (w i j)) (by
      intro k hk
      have := gramSchmidt_inv_triangular ℂ f hk
      rw [hinner] at this
      simpa [hfj] using this)
    have h2 : ∑ j, (starRingEnd ℂ) (w i j) * C i j = ((‖w i‖ : ℂ)) ^ 2 := by
      rw [← hii, hinner]
    have h3 : √(∑ j, ‖(starRingEnd ℂ) (w i j)‖ ^ 2) = ‖w i‖ := by
      rw [EuclideanSpace.norm_eq]; simp
    rw [h2, h3] at hb
    have h4 : ‖w i‖ ^ 2 ≤ a i * ‖w i‖ := by simpa using hb
    rcases (norm_nonneg (w i)).eq_or_lt with h0 | h0
    · rw [← h0]; exact (ha i).le
    · nlinarith
  let T : Matrix (Fin m) (Fin m) ℂ := fun i k => (if k = i then 1 else 0) +
    (if k < i then inner ℂ (w k) (f i) / (‖w k‖ : ℂ) ^ 2 else 0)
  let Wm : Matrix (Fin m) (Fin m) ℂ := fun i j => w i j
  have hC : C = T * Wm := by
    ext i j
    have hdef := congrArg (fun x : EuclideanSpace ℂ (Fin m) => x j) (gramSchmidt_def'' ℂ f i)
    simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at hdef
    rw [hfj] at hdef
    rw [hdef, Matrix.mul_apply]
    simp only [T, Wm, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    congr 1
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext k; simp
    · intro k _; rfl
  have hT : T.det = 1 := by
    rw [Matrix.det_of_lowerTriangular T (by
      intro i k hik
      have hik' : i < k := hik
      simp [T, hik'.ne', hik'.not_gt])]
    simp [T]
  have hG : Wm * Wmᴴ = Matrix.diagonal (fun i => ((‖w i‖ : ℂ)) ^ 2) := by
    ext i k
    have h1 : (Wm * Wmᴴ) i k = inner ℂ (w k) (w i) := by
      rw [hinner, Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      show w i j * (Wmᴴ j k) = _
      rw [Matrix.conjTranspose_apply, mul_comm]
      rfl
    rw [h1]
    by_cases hik : i = k
    · subst hik
      rw [inner_self_eq_norm_sq_to_K]
      simp
    · rw [Matrix.diagonal_apply_ne _ hik]
      exact gramSchmidt_orthogonal ℂ f (Ne.symm hik)
  have hdet : ‖Wm.det‖ ^ 2 = ∏ i, ‖w i‖ ^ 2 := by
    have h1 := congrArg Matrix.det hG
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_diagonal] at h1
    have h2 := congrArg norm h1
    rw [norm_mul, norm_star, norm_prod] at h2
    simpa [sq] using h2
  have hCd : ‖C.det‖ = ‖Wm.det‖ := by
    rw [hC, Matrix.det_mul, hT, one_mul]
  rw [hCd]
  have hprod : ∏ i, ‖w i‖ ^ 2 ≤ (∏ i, a i) ^ 2 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod (fun i _ => by positivity)
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hw_le i) 2)
  rw [← hdet] at hprod
  exact (sq_le_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun i _ => (ha i).le)).mp hprod
end GlobalTheory.CompanionTheory.Ar.FlagSlope
