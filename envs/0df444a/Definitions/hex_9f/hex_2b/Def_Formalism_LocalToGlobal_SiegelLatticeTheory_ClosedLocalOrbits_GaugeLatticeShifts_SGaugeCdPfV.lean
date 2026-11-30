-- Prove2me | Definitions.hex_9f.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfV
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfV
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T22:13:34.070531+00:00
-- url     : https://prove2.me/theorems/9f2b4c6f-5c39-5748-b871-ab207cff9865
-- title:
--   SGauge Cd Pf V
-- statement:
--   Definitions and structural lemmas for SGauge Cd Pf V, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeCdPfV.lean

import Definitions.hex_2b.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfB
import Definitions.hex_9c.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TraceMulConjTransposeReal
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_97.hex_e4.Thm_Formalism_MainNotions_S_Gauge_cM_linT
import Theorems.hex_f5.hex_26.Thm_Formalism_MainNotions_S_Gauge_linT_apply
import Theorems.hex_ee.hex_22.Thm_Formalism_MainNotions_S_Gauge_linT_cM
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal
noncomputable section
namespace Formalism.MainNotions.S.Gauge.CdV
variable {n P Q : ℕ}
local notation "ι" => Fin P ⊕ Fin Q
instance borelSpace_lieU (P Q : ℕ) : BorelSpace (Formalism.BasicNotions.lieU P Q) := ⟨rfl⟩
section Alg
variable (ε : Fin n → Bool) (e : Fin P ⊕ Fin Q ≃ Fin n)
theorem jpq_eq (h1 : ∀ i, ε (e (Sum.inl i)) = true) (h2 : ∀ j, ε (e (Sum.inr j)) = false) :
    Formalism.UG.Jpq P Q = (Formalism.REAL.Jm ε).submatrix e e := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · by_cases h : i = j <;>
      simp [Formalism.UG.Jpq, Formalism.REAL.Jm, Matrix.diagonal_apply, Matrix.one_apply, h, h1, h2, e.injective.eq_iff]
  · simp [Formalism.UG.Jpq, Formalism.REAL.Jm, Matrix.diagonal_apply, e.injective.eq_iff]
  · simp [Formalism.UG.Jpq, Formalism.REAL.Jm, Matrix.diagonal_apply, e.injective.eq_iff]
  · by_cases h : i = j <;>
      simp [Formalism.UG.Jpq, Formalism.REAL.Jm, Matrix.diagonal_apply, Matrix.one_apply, h, h1, h2, e.injective.eq_iff]
theorem mem_lieU_iff (h1 : ∀ i, ε (e (Sum.inl i)) = true) (h2 : ∀ j, ε (e (Sum.inr j)) = false)
    (X : Matrix (Fin n) (Fin n) ℂ) : X.submatrix e e ∈ Formalism.BasicNotions.lieU P Q ↔ Formalism.REAL.inG ε X := by
  show (X.submatrix e e)ᴴ * Formalism.UG.Jpq P Q + Formalism.UG.Jpq P Q * X.submatrix e e = 0 ↔ _
  rw [jpq_eq ε e h1 h2, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  unfold Formalism.REAL.inG
  constructor
  · intro h
    ext i j
    have := congrFun (congrFun h (e.symm i)) (e.symm j)
    simpa using this
  · intro h
    ext i j
    have := congrFun (congrFun h (e i)) (e j)
    simpa using this
theorem inG_linT (t : EL ε) : Formalism.REAL.inG ε (linT ε t) := by
  rw [linT_apply]
  exact inG_of_gLie ε _
variable (h1 : ∀ i, ε (e (Sum.inl i)) = true) (h2 : ∀ j, ε (e (Sum.inr j)) = false)
def phiL : EL ε →ₗ[ℝ] Formalism.BasicNotions.lieU P Q where
  toFun t := ⟨(linT ε t).submatrix e e, (mem_lieU_iff ε e h1 h2 _).2 (inG_linT ε t)⟩
  map_add' s t := by
    apply Subtype.ext
    simp [Matrix.submatrix_add]
  map_smul' c t := by
    apply Subtype.ext
    simp [Matrix.submatrix_smul]
include h1 h2 in
theorem inG_back (Y : Formalism.BasicNotions.lieU P Q) :
    Formalism.REAL.inG ε ((Y : Matrix ι ι ℂ).submatrix e.symm e.symm) := by
  refine (mem_lieU_iff ε e h1 h2 _).1 ?_
  simpa [Matrix.submatrix_submatrix] using Y.2
def phiE : EL ε ≃ₗ[ℝ] Formalism.BasicNotions.lieU P Q :=
  { phiL ε e h1 h2 with
    invFun := fun Y => cM ε ((Y : Matrix ι ι ℂ).submatrix e.symm e.symm)
    left_inv := fun t => by
      show cM ε (((linT ε t).submatrix e e).submatrix e.symm e.symm) = t
      simpa [Matrix.submatrix_submatrix] using cM_linT ε t
    right_inv := fun Y => by
      apply Subtype.ext
      show (linT ε (cM ε ((Y : Matrix ι ι ℂ).submatrix e.symm e.symm))).submatrix e e = Y
      rw [linT_cM (inG_back ε e h1 h2 Y)]
      simp [Matrix.submatrix_submatrix] }
def phiC : EL ε ≃L[ℝ] Formalism.BasicNotions.lieU P Q := (phiE ε e h1 h2).toContinuousLinearEquiv
theorem phiC_coe (t : EL ε) : ((phiC ε e h1 h2 t : Formalism.BasicNotions.lieU P Q) : Matrix ι ι ℂ) = (linT ε t).submatrix e e := rfl
theorem hilbert_schmidt_coordinate_chart (t : EL ε) :
    Cd.hs2 ((phiC ε e h1 h2 t : Formalism.BasicNotions.lieU P Q) : Matrix ι ι ℂ) = ‖t‖ ^ 2 := by
  unfold Cd.hs2
  rw [phiC_coe]
  have e1 : ∑ i, ∑ j, Complex.normSq ((linT ε t).submatrix e e i j) = ∑ a, ∑ b, Complex.normSq (linT ε t a b) :=
    Fintype.sum_equiv e _ _ (fun i => Fintype.sum_equiv e _ _ (fun j => rfl))
  rw [e1, linT_apply]
  have hnorm : ‖t‖ = ‖(((obG ε).repr.symm t : gLie ε) : EuclideanSpace ℝ (Fin n × Fin n × Bool))‖ := by
    rw [← LinearIsometryEquiv.norm_map (obG ε).repr.symm t]
    rfl
  rw [hnorm, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Real.norm_eq_abs, sq_abs, Formalism.MainNotions.S.unrealify, Complex.normSq_mk]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring
end Alg
section Iso
variable (ε : Fin n → Bool) (e : Fin P ⊕ Fin Q ≃ Fin n)
  (h1 : ∀ i, ε (e (Sum.inl i)) = true) (h2 : ∀ j, ε (e (Sum.inr j)) = false)
def mL : EL ε × EL ε →ₗ[ℝ] Matrix ι ι ℂ where
  toFun p := ((phiC ε e h1 h2 p.1 : Formalism.BasicNotions.lieU P Q) : Matrix ι ι ℂ) +
    Complex.I • ((phiC ε e h1 h2 p.2 : Formalism.BasicNotions.lieU P Q) : Matrix ι ι ℂ)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add, smul_add]; abel
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Submodule.coe_smul, RingHom.id_apply, smul_add]
    rw [smul_comm c Complex.I]
theorem mL_apply (p : EL ε × EL ε) : mL ε e h1 h2 p = ((phiC ε e h1 h2 p.1 : Formalism.BasicNotions.lieU P Q) : Matrix ι ι ℂ) +
    Complex.I • ((phiC ε e h1 h2 p.2 : Formalism.BasicNotions.lieU P Q) : Matrix ι ι ℂ) := rfl
end Iso
def rL : Matrix ι ι ℂ →ₗ[ℝ] EuclideanSpace ℝ ((ι × ι) × Fin 2) where
  toFun Z := WithLp.toLp 2 (fun p => if p.2 = 0 then (Z p.1.1 p.1.2).re else (Z p.1.1 p.1.2).im)
  map_add' Z W := by
    ext p
    by_cases h : p.2 = 0 <;> simp [h]
  map_smul' c Z := by
    ext p
    by_cases h : p.2 = 0 <;> simp [h]
theorem rL_apply (Z : Matrix ι ι ℂ) (p : (ι × ι) × Fin 2) :
    rL Z p = if p.2 = 0 then (Z p.1.1 p.1.2).re else (Z p.1.1 p.1.2).im := rfl
theorem norm_rL_sq (Z : Matrix ι ι ℂ) : ‖rL Z‖ ^ 2 = Cd.hs2 Z := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [rL_apply, Real.norm_eq_abs, sq_abs]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  unfold Cd.hs2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Fin.sum_univ_two, Complex.normSq_apply, sq]
section Iso2
variable (ε : Fin n → Bool) (e : Fin P ⊕ Fin Q ≃ Fin n)
  (h1 : ∀ i, ε (e (Sum.inl i)) = true) (h2 : ∀ j, ε (e (Sum.inr j)) = false)
def gL : WithLp 2 (EL ε × EL ε) →ₗ[ℝ] EuclideanSpace ℝ ((ι × ι) × Fin 2) :=
  rL.comp ((mL ε e h1 h2).comp (WithLp.linearEquiv 2 ℝ (EL ε × EL ε)).toLinearMap)
theorem gL_apply (w : WithLp 2 (EL ε × EL ε)) : gL ε e h1 h2 w = rL (mL ε e h1 h2 (WithLp.ofLp w)) := rfl
theorem cross_lemma {A B : Matrix ι ι ℂ} (hA : A ∈ Formalism.BasicNotions.lieU P Q) (hB : B ∈ Formalism.BasicNotions.lieU P Q) :
    Cd.hs2 (A + Complex.I • B) = Cd.hs2 A + Cd.hs2 B := by
  let s : ι → ℂ := Sum.elim (fun _ => 1) (fun _ => -1)
  have hJ : Formalism.UG.Jpq P Q = Matrix.diagonal s := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · by_cases h : i = j <;> simp [Formalism.UG.Jpq, Matrix.diagonal_apply, Matrix.one_apply, h, s]
    · simp [Formalism.UG.Jpq, Matrix.diagonal_apply, s]
    · simp [Formalism.UG.Jpq, Matrix.diagonal_apply, s]
    · by_cases h : i = j <;> simp [Formalism.UG.Jpq, Matrix.diagonal_apply, Matrix.one_apply, h, s]
  have hss : ∀ j, s j * s j = 1 := by
    intro j
    rcases j with j | j <;> simp [s]
  have key : ∀ {M : Matrix ι ι ℂ}, M ∈ Formalism.BasicNotions.lieU P Q → ∀ j k, star (M j k) = -(s k * s j * M k j) := by
    intro M hM j k
    have h := congrFun (congrFun (show Mᴴ * Formalism.UG.Jpq P Q + Formalism.UG.Jpq P Q * M = 0 from hM) k) j
    rw [hJ] at h
    simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply,
      Matrix.zero_apply] at h
    linear_combination (s j) * h - star (M j k) * hss j
  have hT : (∑ j, ∑ k, A j k * star (B j k)).im = 0 := by
    have h1 : star (∑ j, ∑ k, A j k * star (B j k)) = ∑ j, ∑ k, A j k * star (B j k) := by
      simp only [star_sum, star_mul', star_star]
      simp only [key hA, key hB]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    exact Complex.conj_eq_iff_im.1 h1
  have hpt : ∀ j k, Complex.normSq ((A + Complex.I • B) j k) =
      Complex.normSq (A j k) + Complex.normSq (B j k) + 2 * (A j k * star (B j k)).im := by
    intro j k
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  have hsum : ∑ j, ∑ k, (A j k * star (B j k)).im = 0 := by
    rw [← hT, Complex.im_sum]
    simp only [Complex.im_sum]
  unfold Cd.hs2
  simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, add_zero]
theorem norm_gL (w : WithLp 2 (EL ε × EL ε)) : ‖gL ε e h1 h2 w‖ = ‖w‖ := by
  have hsq : ‖gL ε e h1 h2 w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [gL_apply, norm_rL_sq, mL_apply, cross_lemma (phiC ε e h1 h2 _).2 (phiC ε e h1 h2 _).2, hilbert_schmidt_coordinate_chart, hilbert_schmidt_coordinate_chart,
      WithLp.prod_norm_sq_eq_of_L2]
    rfl
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq
theorem jpq_sq_lemma : Formalism.UG.Jpq P Q * Formalism.UG.Jpq P Q = 1 := by
  simp [Formalism.UG.Jpq, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
theorem jpq_herm_lemma_2 : (Formalism.UG.Jpq P Q)ᴴ = Formalism.UG.Jpq P Q := by
  simp [Formalism.UG.Jpq, Matrix.fromBlocks_conjTranspose]
theorem a_mem (Z : Matrix ι ι ℂ) :
    ((1 / 2 : ℂ) • (Z - Formalism.UG.Jpq P Q * Zᴴ * Formalism.UG.Jpq P Q)) ∈ Formalism.BasicNotions.lieU P Q := by
  have jj' : ∀ X : Matrix ι ι ℂ, Formalism.UG.Jpq P Q * (Formalism.UG.Jpq P Q * X) = X := fun X => by
    rw [← Matrix.mul_assoc, jpq_sq_lemma, Matrix.one_mul]
  show _ * Formalism.UG.Jpq P Q + Formalism.UG.Jpq P Q * _ = 0
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, jpq_herm_lemma_2,
    Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_assoc, jj', jpq_sq_lemma, Matrix.mul_one]
  have hs : star (1 / 2 : ℂ) = 1 / 2 := by simp
  rw [hs, ← smul_add]
  have : Zᴴ * Formalism.UG.Jpq P Q - Formalism.UG.Jpq P Q * Z + (Formalism.UG.Jpq P Q * Z - Zᴴ * Formalism.UG.Jpq P Q) = 0 := by abel
  rw [this, smul_zero]
theorem b_mem (Z : Matrix ι ι ℂ) :
    ((-(Complex.I / 2)) • (Z + Formalism.UG.Jpq P Q * Zᴴ * Formalism.UG.Jpq P Q)) ∈ Formalism.BasicNotions.lieU P Q := by
  have jj' : ∀ X : Matrix ι ι ℂ, Formalism.UG.Jpq P Q * (Formalism.UG.Jpq P Q * X) = X := fun X => by
    rw [← Matrix.mul_assoc, jpq_sq_lemma, Matrix.one_mul]
  show _ * Formalism.UG.Jpq P Q + Formalism.UG.Jpq P Q * _ = 0
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, jpq_herm_lemma_2,
    Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_assoc, jj', jpq_sq_lemma, Matrix.mul_one]
  have hs : star (-(Complex.I / 2)) = Complex.I / 2 := by
    first | (simp [Complex.conj_I]; done) | (simp [Complex.conj_I]; ring)
  rw [hs, neg_smul, add_comm (Formalism.UG.Jpq P Q * Z) (Zᴴ * Formalism.UG.Jpq P Q), add_neg_cancel]
theorem ab_sum (Z : Matrix ι ι ℂ) :
    (1 / 2 : ℂ) • (Z - Formalism.UG.Jpq P Q * Zᴴ * Formalism.UG.Jpq P Q) +
      Complex.I • ((-(Complex.I / 2)) • (Z + Formalism.UG.Jpq P Q * Zᴴ * Formalism.UG.Jpq P Q)) = Z := by
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (-(Z i j + (Formalism.UG.Jpq P Q * Zᴴ * Formalism.UG.Jpq P Q) i j) / 2) * Complex.I_sq
theorem gL_surj : Function.Surjective (gL ε e h1 h2) := by
  intro y
  let Z : Matrix ι ι ℂ := fun i j => (y ((i, j), 0) : ℂ) + (y ((i, j), 1) : ℂ) * Complex.I
  let A : Formalism.BasicNotions.lieU P Q := ⟨_, a_mem Z⟩
  let B : Formalism.BasicNotions.lieU P Q := ⟨_, b_mem Z⟩
  refine ⟨WithLp.toLp 2 ((phiC ε e h1 h2).symm A, (phiC ε e h1 h2).symm B), ?_⟩
  rw [gL_apply, WithLp.ofLp_toLp, mL_apply]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  rw [show ((A : Matrix ι ι ℂ) + Complex.I • (B : Matrix ι ι ℂ)) = Z from ab_sum Z]
  ext p
  rw [rL_apply]
  rcases p with ⟨⟨i, j⟩, k⟩
  fin_cases k <;> simp [Z]
def gI : WithLp 2 (EL ε × EL ε) ≃ₗᵢ[ℝ] EuclideanSpace ℝ ((ι × ι) × Fin 2) :=
  LinearIsometryEquiv.ofSurjective { toLinearMap := gL ε e h1 h2, norm_map' := norm_gL ε e h1 h2 } (gL_surj ε e h1 h2)
end Iso2
section Meas
def MpCF (κ : Type) [Fintype κ] : Prop :=
  MeasurePreserving (fun y : EuclideanSpace ℝ (κ × Fin 2) => fun k => (y (k, 0) : ℂ) + (y (k, 1) : ℂ) * Complex.I)
    volume volume
variable (ε : Fin n → Bool) (e : Fin P ⊕ Fin Q ≃ Fin n)
  (h1 : ∀ i, ε (e (Sum.inl i)) = true) (h2 : ∀ j, ε (e (Sum.inr j)) = false)
def aF (p : EL ε × EL ε) : (ι × ι) → ℂ := Formalism.BasicNotions.entries (mL ε e h1 h2 p)
end Meas
end Formalism.MainNotions.S.Gauge.CdV


