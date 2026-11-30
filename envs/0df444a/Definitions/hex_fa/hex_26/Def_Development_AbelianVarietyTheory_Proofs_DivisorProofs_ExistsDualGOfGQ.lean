-- Prove2me | Definitions.hex_fa.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualGOfGQ
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualGOfGQ
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T16:03:46.619275+00:00
-- url     : https://prove2.me/theorems/fa26c317-8cd4-4348-a152-aeedd60cf1d5
-- title:
--   Exists Dual GOf GQ
-- statement:
--   Definitions and structural lemmas for Exists Dual GOf GQ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDualGOfGQ.lean

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_db.hex_70.Thm_GlobalTheory_DualPairCheck_gram_star
import Theorems.hex_20.hex_81.Thm_GlobalTheory_LatVac_gram_det_isUnit
import Theorems.hex_ae.hex_94.Thm_GlobalTheory_LatVac_gram_star
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_a1.hex_e1.Thm_P2M_Formalism_BasicNotions_Examples__star_isIntegral_8bceb60418dc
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
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.DualSwap
section Alg
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
def invT : GL n A →* GL n A where
  toFun g := ⟨((g⁻¹ : GL n A) : Matrix n n A)ᵀ, (g : Matrix n n A)ᵀ,
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (by simp [Matrix.transpose_mul])
theorem invT_mem (σ : A →+* A) {J J' : Matrix n n A} (h : J'ᵀ * J = 1) {g : GL n A}
    (hg : g ∈ Formalism.UG.UJ σ J') : invT g ∈ Formalism.UG.UJ σ J := by
  have h' : J * J'ᵀ = 1 := mul_eq_one_comm.1 h
  have hg' : (g : Matrix n n A)ᵀ * J'ᵀ * (g : Matrix n n A).map σ = J'ᵀ := by
    have := congrArg Matrix.transpose (show Formalism.UG.cT σ (g : Matrix n n A) * J' * (g : Matrix n n A) = J' from hg)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Formalism.UG.cT, Matrix.transpose_transpose, ← Matrix.mul_assoc] at this
    exact this
  show ((g⁻¹ : GL n A) : Matrix n n A).map σ * J * ((g⁻¹ : GL n A) : Matrix n n A)ᵀ = J
  have e1 : ((g⁻¹ : GL n A) : Matrix n n A)ᵀ * (g : Matrix n n A)ᵀ = 1 := (invT g).val_inv
  have e2 : ((g⁻¹ : GL n A) : Matrix n n A).map σ * (g : Matrix n n A).map σ = 1 := by
    rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one σ (map_zero σ) (map_one σ)]
  have e3 : ((g⁻¹ : GL n A) : Matrix n n A).map σ * J * ((g⁻¹ : GL n A) : Matrix n n A)ᵀ * J'ᵀ = 1 := by
    rw [← hg']
    calc _ = ((g⁻¹ : GL n A) : Matrix n n A).map σ * (J * (((g⁻¹ : GL n A) : Matrix n n A)ᵀ * (g : Matrix n n A)ᵀ) * J'ᵀ) *
          (g : Matrix n n A).map σ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [e1, Matrix.mul_one, h', Matrix.mul_one, e2]
  calc _ = ((g⁻¹ : GL n A) : Matrix n n A).map σ * J * ((g⁻¹ : GL n A) : Matrix n n A)ᵀ * J'ᵀ * J := by
        rw [Matrix.mul_assoc _ J'ᵀ, h, Matrix.mul_one]
    _ = J := by rw [e3, Matrix.one_mul]
end Alg
section Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
def formLat (G : Matrix (Fin n) (Fin n) E) (Λ : Submodule (𝓞 E) (Fin n → E)) : Submodule (𝓞 E) (Fin n → E) where
  carrier := {y | ∃ x ∈ Λ, y = star x ᵥ* G}
  zero_mem' := ⟨0, Λ.zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, Λ.add_mem hx hy, by rw [star_add, Matrix.add_vecMul]⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, rfl⟩
    refine ⟨(⟨star (c : E), Formalism.BasicNotions.Examples₂.star_isIntegral _ c.2⟩ : 𝓞 E) • x, Λ.smul_mem _ hx, ?_⟩
    change (c : E) • (star x ᵥ* G) = star (star (c : E) • x) ᵥ* G
    rw [star_smul, star_star, Matrix.smul_vecMul]
theorem formLat_isLattice {G : Matrix (Fin n) (Fin n) E} (hG : IsUnit G.det) {Λ : Submodule (𝓞 E) (Fin n → E)}
    (h : Submodule.IsLattice E Λ) : Submodule.IsLattice E (formLat G Λ) where
  fg := by
    obtain ⟨s, hs⟩ := h.fg
    classical
    refine ⟨s.image fun x => star x ᵥ* G, le_antisymm (Submodule.span_le.2 ?_) ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact ⟨x, hs ▸ Submodule.subset_span hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [← hs] at hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
      | zero => simp
      | add x y _ _ hx hy => rw [star_add, Matrix.add_vecMul]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        have := Submodule.smul_mem _ (⟨star (c : E), Formalism.BasicNotions.Examples₂.star_isIntegral _ c.2⟩ : 𝓞 E) hx
        change star ((c : E) • x) ᵥ* G ∈ _
        rw [star_smul, Matrix.smul_vecMul]
        exact this
  span_eq_top := by
    rw [eq_top_iff]
    intro y _
    have hy : y = star (star (y ᵥ* G⁻¹)) ᵥ* G := by
      rw [star_star, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hG, Matrix.vecMul_one]
    have hx : star (y ᵥ* G⁻¹) ∈ Submodule.span E (Λ : Set (Fin n → E)) := h.span_eq_top ▸ Submodule.mem_top
    rw [hy]
    generalize star (y ᵥ* G⁻¹) = x at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [star_add, Matrix.add_vecMul]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [star_smul, Matrix.smul_vecMul]
      exact Submodule.smul_mem _ _ hx
theorem form_dual {G : Matrix (Fin n) (Fin n) E} (hG : IsUnit G.det) (hh : Gᴴ = G) (x y : Fin n → E) :
    ∑ i, ∑ j, star ((star x ᵥ* G) i) * G⁻¹ᵀ i j * (star y ᵥ* G) j = star (∑ i, ∑ j, star (x i) * G i j * y j) := by
  have h1 : ∀ (M : Matrix (Fin n) (Fin n) E) (a b : Fin n → E), ∑ i, ∑ j, star (a i) * M i j * b j = star a ⬝ᵥ (M *ᵥ b) := by
    intro M a b
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [h1, h1, Matrix.mulVec_transpose, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hG, Matrix.vecMul_one,
    Matrix.star_vecMul, star_star, hh, ← star_dotProduct_star, star_star, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.star_mulVec, hh]
theorem formLat_selfDual {G : Matrix (Fin n) (Fin n) E} (hG : IsUnit G.det) (hh : Gᴴ = G) {Λ : Submodule (𝓞 E) (Fin n → E)}
    (h : ∀ y, y ∈ Λ ↔ ∀ x ∈ Λ, ∃ b : 𝓞 E, (b : E) = ∑ i, ∑ j, star (x i) * G i j * y j) (y : Fin n → E) :
    y ∈ formLat G Λ ↔ ∀ x ∈ formLat G Λ, ∃ b : 𝓞 E, (b : E) = ∑ i, ∑ j, star (x i) * G⁻¹ᵀ i j * y j := by
  have hy : y = star (star (y ᵥ* G⁻¹)) ᵥ* G := by
    rw [star_star, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hG, Matrix.vecMul_one]
  constructor
  · rintro ⟨z, hz, rfl⟩ _ ⟨x, hx, rfl⟩
    obtain ⟨b, hb⟩ := (h z).1 hz x hx
    exact ⟨⟨star (b : E), Formalism.BasicNotions.Examples₂.star_isIntegral _ b.2⟩, by rw [form_dual hG hh, ← hb]; rfl⟩
  · intro H
    refine ⟨_, (h _).2 fun x hx => ?_, hy⟩
    obtain ⟨b, hb⟩ := H _ ⟨x, hx, rfl⟩
    rw [hy, form_dual hG hh] at hb
    exact ⟨⟨star (b : E), Formalism.BasicNotions.Examples₂.star_isIntegral _ b.2⟩, by
      change star (b : E) = _
      rw [hb, star_star]⟩
theorem toLin_apply (M : Matrix (Fin n) (Fin n) E) (x y : Fin n → E) :
    Matrix.toLinearMapₛₗ₂' E (starRingEnd E) (RingHom.id E) M x y = ∑ i, ∑ j, star (x i) * M i j * y j := by
  rw [Matrix.toLinearMapₛₗ₂'_apply]
  simp [starRingEnd_apply, mul_comm, mul_left_comm, mul_assoc]
end Lat
variable {D : D7}
theorem gram_herm (S : HSp D) : S.gramᴴ = S.gram :=
  Matrix.ext fun i j => GlobalTheory.LatVac.gram_star S j i
theorem gramInvT_star (S : HSp D) (i j : Fin S.rank) : star (S.gram⁻¹ᵀ i j) = S.gram⁻¹ᵀ j i := by
  have : (S.gram⁻¹)ᴴ = S.gram⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, gram_herm]
  exact congrFun (congrFun this i) j
@[reducible] def dualSp (S : HSp D) (Λ : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (hΛ : IsSelfDualC S Λ) : HSp D where
  V := Fin S.rank → D.host.E
  hT := Matrix.toLinearMapₛₗ₂' D.host.E (starRingEnd D.host.E) (RingHom.id D.host.E) S.gram⁻¹ᵀ
  herm := ⟨fun x y => by
    rw [toLin_apply, toLin_apply, starRingEnd_apply, star_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul', star_mul', star_star, gramInvT_star]; ring⟩
  nondeg := by
    have hd := GlobalTheory.LatVac.gram_det_isUnit S
    constructor
    · intro x hx
      have h1 : star x ᵥ* S.gram⁻¹ᵀ = 0 := by
        funext j
        have := hx (Pi.single j 1)
        rw [toLin_apply] at this
        simpa [Pi.single_apply, Matrix.vecMul, dotProduct] using this
      have h2 := congrArg (· ᵥ* S.gramᵀ) h1
      simp only [Matrix.vecMul_vecMul, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hd, Matrix.transpose_one,
        Matrix.vecMul_one, Matrix.zero_vecMul] at h2
      exact star_eq_zero.1 h2
    · intro y hy
      have h1 : S.gram⁻¹ᵀ *ᵥ y = 0 := by
        funext j
        have := hy (Pi.single j 1)
        rw [toLin_apply] at this
        simpa [Pi.single_apply, Matrix.mulVec, dotProduct, apply_ite] using this
      have h2 := congrArg (S.gramᵀ *ᵥ ·) h1
      simp only [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hd, Matrix.transpose_one,
        Matrix.one_mulVec, Matrix.mulVec_zero] at h2
      exact h2
  rank := S.rank
  rank_eq := Module.finrank_fin_fun _
  frame := Pi.basisFun _ _
  sig := S.sig
  L0 := formLat S.gram Λ
  standardTuple_isLattice := formLat_isLattice (GlobalTheory.LatVac.gram_det_isUnit S) hΛ.1
  baseLattice_isUnimodular := by
    ext y
    rw [formLat_selfDual (GlobalTheory.LatVac.gram_det_isUnit S) (gram_herm S) hΛ.2]
    simp only [Formalism.HermitianLatticesTheory.dual, Formalism.E.hdual, Submodule.mem_iInf, Submodule.mem_comap, Submodule.mem_one,
      LinearMap.restrictScalars_apply, toLin_apply]
variable (S : HSp D) (Λ : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (hΛ : IsSelfDualC S Λ)
theorem dualSp_gram : (dualSp S Λ hΛ).gram = S.gram⁻¹ᵀ := by
  refine Matrix.ext fun i j => ?_
  change Matrix.toLinearMapₛₗ₂' D.host.E (starRingEnd D.host.E) (RingHom.id D.host.E) S.gram⁻¹ᵀ
    (Pi.basisFun _ _ i) (Pi.basisFun _ _ j) = _
  rw [toLin_apply]
  simp [Pi.single_apply, apply_ite]
theorem gram_dual_mul : (dualSp S Λ hΛ).gramᵀ * S.gram = 1 := by
  rw [dualSp_gram, Matrix.transpose_transpose, Matrix.nonsing_inv_mul _ (GlobalTheory.LatVac.gram_det_isUnit S)]
def dualG : GA D (dualSp S Λ hΛ) →* GA D S :=
  (invT.comp (matHom (dualSp S Λ hΛ))).codRestrict (HR (AF D.host.F) D.sp.cm.sig S.gram) fun g =>
    invT_mem _ (J' := JR (AF D.host.F) (dualSp S Λ hΛ).gram) (by
      rw [JR, JR, ← Matrix.transpose_map, ← Matrix.map_mul, gram_dual_mul,
        Matrix.map_one _ (map_zero _) (map_one _)]) g.2
end GlobalTheory.DualSwap
end


