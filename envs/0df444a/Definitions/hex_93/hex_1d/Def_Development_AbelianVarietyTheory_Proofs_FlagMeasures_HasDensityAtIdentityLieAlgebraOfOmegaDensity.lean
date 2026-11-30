-- Prove2me | Definitions.hex_93.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDensityAtIdentityLieAlgebraOfOmegaDensity
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDensityAtIdentityLieAlgebraOfOmegaDensity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:18:08.466206+00:00
-- url     : https://prove2.me/theorems/931d07ae-218a-549c-9cdc-db29a673539b
-- title:
--   Has Density At Identity Lie Algebra Of Omega Density
-- statement:
--   Definitions and structural lemmas for Has Density At Identity Lie Algebra Of Omega Density, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasDensityAtIdentityLieAlgebraOfOmegaDensity.lean

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DensityInChartStatement
import Definitions.hex_13.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueHaarDensityAtIdentityStatement
import Definitions.hex_1a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarUpqHasOmegaDensity
import Definitions.hex_21.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaDensityUpqUniqueAndSmul
import Definitions.hex_ac.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOmegaLebesgueMeasure
import Definitions.hex_ac.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousMatExp
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_50.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousGrpHom
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fb.hex_52.Thm_GlobalTheory_UpqExpChart_exp_twist
import Theorems.hex_1e.hex_18.Thm_GlobalTheory_UpqTopology_jpq_sq
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
namespace GlobalTheory.OmegaFrobenius
open Formalism.BasicNotions (lieU UpqT entries IsOmegaLeb ballU OmegaDensity)
def realify (n : ℕ) : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin n × Bool) where
  toFun X := WithLp.toLp 2 (realifyFun X)
  invFun := unrealify
  map_add' X Y := by
    ext ⟨i, j, b⟩; cases b <;> simp [realifyFun]
  map_smul' c X := by
    ext ⟨i, j, b⟩; cases b <;> simp [realifyFun]
  left_inv X := by
    ext i j; simp [realifyFun, unrealify]
  right_inv x := by
    ext ⟨i, j, b⟩; cases b <;> simp [realifyFun, unrealify]
theorem inner_realify {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    ⟪realify n X, realify n Y⟫_ℝ = (Xᴴ * Y).trace.re := by
  show ⟪WithLp.toLp 2 (realifyFun X), WithLp.toLp 2 (realifyFun Y)⟫_ℝ = _
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_bool, realifyFun, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, RCLike.inner_apply, conj_trivial, if_true,
    Bool.false_eq_true, if_false, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
open scoped Matrix.Norms.Operator in
theorem mem_lieOf_UH {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (hH : H * H = 1) (X : Matrix (Fin N) (Fin N) ℂ) :
    X ∈ lieOf (UH H) ↔ Xᴴ * H + H * X = 0 := by
  constructor
  · intro hX
    have hexp : ∀ t : ℝ, NormedSpace.exp (t • (H * (-X)ᴴ * H)) = NormedSpace.exp (t • X) := by
      intro t
      have h := GlobalTheory.UpqExpChart.exp_twist hH (hX t)
      have e1 : H * (-((t : ℂ) • X))ᴴ * H = t • (H * (-X)ᴴ * H) := by
        have hs : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
        rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_smul, hs, Matrix.conjTranspose_neg, Complex.coe_smul,
          Matrix.mul_neg, Matrix.mul_smul, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul, smul_neg]
      rw [e1, Complex.coe_smul] at h
      exact h
    have d1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (H * (-X)ᴴ * H) (0 : ℝ)
    have d2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
    have d1' : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • X))
        (NormedSpace.exp ((0 : ℝ) • (H * (-X)ᴴ * H)) * (H * (-X)ᴴ * H)) 0 :=
      d1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (hexp t).symm)
    have hYX := d1'.unique d2
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hYX
    have hHH : ∀ W : Matrix (Fin N) (Fin N) ℂ, H * (H * W) = W := fun W => by
      rw [← Matrix.mul_assoc, hH, Matrix.one_mul]
    calc Xᴴ * H + H * X = Xᴴ * H + H * (H * (-X)ᴴ * H) := by rw [hYX]
      _ = 0 := by rw [Matrix.mul_assoc H, hHH, Matrix.conjTranspose_neg, Matrix.neg_mul, add_neg_cancel]
  · intro hX t
    apply GlobalTheory.UpqExpChart.exp_unitary hH
    have hs : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
    rw [Matrix.conjTranspose_smul, hs, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX, smul_zero]
variable {n P Q : ℕ}
def coord (e : Fin P ⊕ Fin Q ≃ Fin n) :
    Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin n × Bool) :=
  (Matrix.reindexLinearEquiv ℝ ℂ e e).trans (realify n)
theorem inner_coord (e : Fin P ⊕ Fin Q ≃ Fin n) (X Y : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ) :
    ⟪coord e X, coord e Y⟫_ℝ = (Xᴴ * Y).trace.re := by
  have h : ∀ Z : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ, coord e Z = realify n (Z.submatrix e.symm e.symm) :=
    fun Z => rfl
  rw [h, h, inner_realify, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  rw [Equiv.sum_comp e.symm (fun j => (Xᴴ * Y) j j)]
abbrev form (e : Fin P ⊕ Fin Q ≃ Fin n) : Matrix (Fin n) (Fin n) ℂ := (Formalism.UG.Jpq P Q).submatrix e.symm e.symm
theorem form_sq (e : Fin P ⊕ Fin Q ≃ Fin n) : form e * form e = 1 := by
  show (Formalism.UG.Jpq P Q).submatrix e.symm e.symm * (Formalism.UG.Jpq P Q).submatrix e.symm e.symm = 1
  rw [Matrix.submatrix_mul_equiv, GlobalTheory.UpqExpChart.jpq_sq, Matrix.submatrix_one_equiv]
theorem submatrix_mem_lieOf (e : Fin P ⊕ Fin Q ≃ Fin n) (X : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ) :
    X.submatrix e.symm e.symm ∈ lieOf (UH (form e)) ↔ X ∈ lieU P Q := by
  rw [mem_lieOf_UH _ (form_sq e)]
  show _ ↔ Xᴴ * Formalism.UG.Jpq P Q + Formalism.UG.Jpq P Q * X = 0
  show (X.submatrix e.symm e.symm)ᴴ * (Formalism.UG.Jpq P Q).submatrix e.symm e.symm +
    (Formalism.UG.Jpq P Q).submatrix e.symm e.symm * X.submatrix e.symm e.symm = 0 ↔ _
  have hadd : ∀ A B : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ,
      (A + B).submatrix e.symm e.symm = A.submatrix e.symm e.symm + B.submatrix e.symm e.symm := fun A B => rfl
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← hadd]
  constructor
  · intro h
    ext i j
    have := congrFun (congrFun h (e i)) (e j)
    simpa using this
  · intro h
    simp [h]
theorem map_lieU (e : Fin P ⊕ Fin Q ≃ Fin n) :
    (lieU P Q).map (coord e).toLinearMap = lieE (UH (form e)) := by
  have hset : ((fun X => (WithLp.equiv 2 _).symm (realifyFun X)) '' lieOf (UH (form e)) :
      Set (EuclideanSpace ℝ (Fin n × Fin n × Bool))) = ((lieU P Q).map (coord e).toLinearMap : Set _) := by
    ext v
    rw [Submodule.map_coe]
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨Y, hY, rfl⟩
      have hXY : (Y.submatrix e e).submatrix e.symm e.symm = Y := by ext i j; simp
      refine ⟨Y.submatrix e e, (submatrix_mem_lieOf e _).1 (by rw [hXY]; exact hY), ?_⟩
      exact congrArg (fun Z => WithLp.toLp 2 (realifyFun Z)) hXY
    · rintro ⟨X, hX, rfl⟩
      exact ⟨X.submatrix e.symm e.symm, (submatrix_mem_lieOf e X).2 hX, rfl⟩
  unfold lieE
  rw [hset, Submodule.span_eq]
def lieCoord (e : Fin P ⊕ Fin Q ≃ Fin n) : lieU P Q ≃L[ℝ] lieE (UH (form e)) :=
  ((coord e).ofSubmodules _ _ (map_lieU e)).toContinuousLinearEquiv
theorem coe_lieCoord (e : Fin P ⊕ Fin Q ≃ Fin n) (X : lieU P Q) :
    (lieCoord e X : EuclideanSpace ℝ (Fin n × Fin n × Bool)) = coord e X := rfl
theorem trace_im (A B : lieU P Q) : (A.1ᴴ * B.1).trace.im = 0 := by
  have hJ := GlobalTheory.UpqExpChart.jpq_sq P Q
  have hA : A.1ᴴ * Formalism.UG.Jpq P Q + Formalism.UG.Jpq P Q * A.1 = 0 := A.2
  have hB : B.1ᴴ * Formalism.UG.Jpq P Q + Formalism.UG.Jpq P Q * B.1 = 0 := B.2
  have key : ∀ Z : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ,
      Zᴴ * Formalism.UG.Jpq P Q + Formalism.UG.Jpq P Q * Z = 0 → Zᴴ = -(Formalism.UG.Jpq P Q * Z * Formalism.UG.Jpq P Q) := by
    intro Z hZ
    have h1 : Zᴴ * Formalism.UG.Jpq P Q = -(Formalism.UG.Jpq P Q * Z) := eq_neg_of_add_eq_zero_left hZ
    calc Zᴴ = Zᴴ * Formalism.UG.Jpq P Q * Formalism.UG.Jpq P Q := by rw [Matrix.mul_assoc, hJ, Matrix.mul_one]
      _ = -(Formalism.UG.Jpq P Q * Z * Formalism.UG.Jpq P Q) := by rw [h1, Matrix.neg_mul]
  have h1 : (A.1ᴴ * B.1).trace = -(Formalism.UG.Jpq P Q * A.1 * (Formalism.UG.Jpq P Q * B.1)).trace := by
    rw [key A.1 hA, Matrix.neg_mul, Matrix.trace_neg]
    simp only [Matrix.mul_assoc]
  have h2 : star (A.1ᴴ * B.1).trace = -(Formalism.UG.Jpq P Q * B.1 * (Formalism.UG.Jpq P Q * A.1)).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, key B.1 hB,
      Matrix.neg_mul, Matrix.trace_neg]
    simp only [Matrix.mul_assoc]
  have h3 : star (A.1ᴴ * B.1).trace = (A.1ᴴ * B.1).trace := by
    rw [h2, h1, Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp h3
theorem norm_sq_add (e : Fin P ⊕ Fin Q ≃ Fin n) (A B : lieU P Q) :
    ‖coord e (A.1 + Complex.I • B.1)‖ ^ 2 = ‖coord e A.1‖ ^ 2 + ‖coord e B.1‖ ^ 2 := by
  have hn : ∀ Z, ‖coord e Z‖ ^ 2 = (Zᴴ * Z).trace.re := fun Z => by
    rw [← real_inner_self_eq_norm_sq, inner_coord]
  rw [hn, hn, hn]
  have e1 := trace_im A B
  have e2 := trace_im B A
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  have hZ : (A.1 + Complex.I • B.1)ᴴ * (A.1 + Complex.I • B.1) =
      A.1ᴴ * A.1 + B.1ᴴ * B.1 + Complex.I • (A.1ᴴ * B.1) - Complex.I • (B.1ᴴ * A.1) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hI]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, neg_mul,
      Complex.I_mul_I, neg_neg, one_smul, neg_smul, smul_neg]
    abel
  rw [hZ]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.sub_re,
    Complex.mul_re, Complex.I_re, Complex.I_im]
  linarith [e1, e2]
def cplxIsom (e : Fin P ⊕ Fin Q ≃ Fin n) :
    WithLp 2 (lieE (UH (form e)) × lieE (UH (form e))) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n × Fin n × Bool) where
  toFun p := coord e (((lieCoord e).symm p.fst).1 + Complex.I • ((lieCoord e).symm p.snd).1)
  map_add' p q := by
    rw [← map_add]; congr 1
    simp only [WithLp.add_fst, WithLp.add_snd, map_add, Submodule.coe_add, smul_add]
    abel
  map_smul' c p := by
    rw [RingHom.id_apply, ← map_smul]; congr 1
    simp only [WithLp.smul_fst, WithLp.smul_snd, map_smul, Submodule.coe_smul, smul_add]
    rw [smul_comm c Complex.I]
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    refine (norm_sq_add e _ _).trans ?_
    rw [← coe_lieCoord, ← coe_lieCoord, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    rfl
def emb (e : Fin P ⊕ Fin Q ≃ Fin n) (g : UpqT P Q) : PI.MtM n :=
  Matrix.of.symm (Matrix.reindex e e (UpqT.mat g))
end GlobalTheory.OmegaFrobenius


