-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcS.LT.WSp.witt_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:22:21.675219+00:00
-- url     : https://prove2.me/submissions/f4c45a66-79c6-4bfb-b9ed-5f5485413a30

import Mathlib
import Definitions.hex_7c.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSSplS
import Definitions.hex_94.hex_1c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSGLP
import Definitions.hex_09.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSWSp
import Theorems.hex_46.hex_0a.Thm_Formalism_L2_SG_Pf_NcS_LT_WSp_dl_apply
import Theorems.hex_2b.hex_d5.Thm_Formalism_L2_SG_Pf_NcS_LT_WSp_eq_of_dot
import Theorems.hex_ee.hex_b2.Thm_Formalism_L2_SG_Pf_NcS_LT_WSp_indep_coord
import Theorems.hex_92.hex_25.Thm_Formalism_L2_SG_Pf_NcS_LT_WSp_mat_ext
import Theorems.hex_3d.hex_25.Thm_Formalism_L2_SG_Pf_NcS_LT_WSp_map_mulVec
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_56.hex_e3.Thm_Formalism_L2_SG_Pf_NcS_LT_GLP_glPair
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
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcS Formalism.L2.SG.Pf.NcS.LT
open Formalism.L2.SG.Pf.NcS.LT.WSp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.SG.Pf.NcS.LT.WSp
theorem _root_.solution (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (hJ : IsHermND σ J)
    (v : HeightOneSpectrum (𝓞 F)) (π₁ π₂ : Fv F v ⊗[F] E →+* Fv F v)
    (hσ1 : ∀ s, π₁ (sigR (Fv F v) σ s) = π₂ s) (hσ2 : ∀ s, π₂ (sigR (Fv F v) σ s) = π₁ s)
    (hinj : ∀ s t, π₁ s = π₁ t → π₂ s = π₂ t → s = t)
    (hsur : ∀ p q : Fv F v, ∃ s, π₁ s = p ∧ π₂ s = q) {m : ℕ} (X Y : TupV (E := E) v n m)
    (hX : LinearIndependent (Fv F v ⊗[F] E) X) (hY : LinearIndependent (Fv F v ⊗[F] E) Y)
    (hG : gramR (Fv F v) σ J X = gramR (Fv F v) σ J Y) : ∃ g : HA (Fv F v) σ J, g • X = Y := by
  classical
  set J1 : Matrix (Fin n) (Fin n) (Fv F v) := (JR (F := F) (Fv F v) J).map π₁ with hJ1
  have hJ2 : (JR (F := F) (Fv F v) J).map π₂ = J1ᵀ := by
    ext i j
    simp only [Matrix.map_apply, transpose_apply, hJ1, JR]
    rw [← hσ1, (fun x => by simp [sigR, inclR] : ∀ x : E, sigR (Fv F v) σ (inclR (F := F) (Fv F v) x) =
      inclR (F := F) (Fv F v) (σ x)), hJ.1 j i]
  have hdetJ : IsUnit J1.det := by
    have e1 : J1.det = π₁ (JR (F := F) (Fv F v) J).det := (RingHom.map_det π₁ _).symm
    have e2 : (JR (F := F) (Fv F v) J).det = inclR (F := F) (Fv F v) J.det := (RingHom.map_det (inclR (F := F) (Fv F v)) J).symm
    rw [e1, e2]
    exact ((Ne.isUnit hJ.2).map (inclR (F := F) (Fv F v))).map π₁

  have hform : ∀ x y : Fin n → (Fv F v) ⊗[F] E,
      π₁ (hR (Fv F v) σ J x y) = (fun i => π₂ (x i)) ⬝ᵥ (J1 *ᵥ fun i => π₁ (y i)) := by
    intro x y
    simp only [hR, Formalism.UG.hform, map_sum, map_mul, hσ1, dotProduct, mulVec, Finset.mul_sum, hJ1,
      Matrix.map_apply, mul_assoc]
  set x1 : Fin m → Fin n → (Fv F v) := fun j i => π₁ (X j i)
  set y1 : Fin m → Fin n → (Fv F v) := fun j i => π₁ (Y j i)
  set x2 : Fin m → Fin n → (Fv F v) := fun j i => π₂ (X j i)
  set y2 : Fin m → Fin n → (Fv F v) := fun j i => π₂ (Y j i)
  have hsur1 : ∀ p : (Fv F v), ∃ s, π₁ s = p ∧ π₂ s = 0 := fun p => hsur p 0
  have hsur2 : ∀ p : (Fv F v), ∃ s, π₂ s = p ∧ π₁ s = 0 := fun p => (hsur 0 p).imp fun _ h => ⟨h.2, h.1⟩
  have hinj' : ∀ s t, π₂ s = π₂ t → π₁ s = π₁ t → s = t := fun s t h2 h1 => hinj s t h1 h2
  have hx1 : LinearIndependent (Fv F v) x1 := indep_coord π₁ π₂ hinj hsur1 X hX
  have hy1 : LinearIndependent (Fv F v) y1 := indep_coord π₁ π₂ hinj hsur1 Y hY
  have hx2 : LinearIndependent (Fv F v) x2 := indep_coord π₂ π₁ hinj' hsur2 X hX
  have hy2 : LinearIndependent (Fv F v) y2 := indep_coord π₂ π₁ hinj' hsur2 Y hY

  have hvecinj : ∀ u : Fin n → (Fv F v), u ᵥ* J1 = 0 → u = 0 := by
    intro u hu
    have : u = (u ᵥ* J1) ᵥ* J1⁻¹ := by rw [vecMul_vecMul, mul_nonsing_inv _ hdetJ, vecMul_one]
    rw [this, hu, zero_vecMul]
  have hforms : ∀ z : Fin m → Fin n → (Fv F v), LinearIndependent (Fv F v) z →
      LinearIndependent (Fv F v) (fun j => dl (z j ᵥ* J1)) := by
    intro z hz
    rw [Fintype.linearIndependent_iff] at hz ⊢
    intro c hc
    apply hz c
    apply hvecinj
    apply eq_of_dot
    intro w
    have e := LinearMap.congr_fun hc w
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, dl_apply, smul_eq_mul,
      LinearMap.zero_apply] at e
    have key : ∀ u, (u ᵥ* J1) ⬝ᵥ w = dl (J1 *ᵥ w) u := fun u => by
      rw [dl_apply, ← dotProduct_mulVec, dotProduct_comm]
    rw [key, zero_dotProduct, map_sum]
    refine (Finset.sum_congr rfl fun x _ => ?_).trans e
    rw [map_smul, ← key, smul_eq_mul]
  have hpair : ∀ i j, dl (x2 i ᵥ* J1) (x1 j) = dl (y2 i ᵥ* J1) (y1 j) := by
    intro i j
    rw [dl_apply, dl_apply, ← dotProduct_mulVec, ← dotProduct_mulVec]
    have e := congrFun (congrFun hG i) j
    simp only [gramR] at e
    have e1 := hform (X i) (X j)
    have e2 := hform (Y i) (Y j)
    rw [e] at e1
    exact e1.symm.trans e2
  obtain ⟨A, hAx, hAη⟩ := GLP.glPair x1 y1 (fun j => dl (x2 j ᵥ* J1)) (fun j => dl (y2 j ᵥ* J1)) hx1 hy1
    (hforms x2 hx2) (hforms y2 hy2) hpair
  set Am := LinearMap.toMatrix' (A : (Fin n → (Fv F v)) →ₗ[(Fv F v)] (Fin n → (Fv F v)))
  set Ai := LinearMap.toMatrix' (A.symm : (Fin n → (Fv F v)) →ₗ[(Fv F v)] (Fin n → (Fv F v)))
  have hAm : ∀ w, Am *ᵥ w = A w := fun w => LinearMap.toMatrix'_mulVec _ w
  have hAAi : Am * Ai = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    ext w
    simp
  have hAiA : Ai * Am = 1 := mul_eq_one_comm.mp hAAi
  have hJJ : J1 * J1⁻¹ = 1 := mul_nonsing_inv _ hdetJ
  have hJJ' : J1⁻¹ * J1 = 1 := nonsing_inv_mul _ hdetJ
  set B : Matrix (Fin n) (Fin n) (Fv F v) := (J1 * Ai * J1⁻¹)ᵀ
  set Bi : Matrix (Fin n) (Fin n) (Fv F v) := (J1 * Am * J1⁻¹)ᵀ
  have hBBi : B * Bi = 1 := by
    rw [← transpose_mul, ← transpose_one]
    congr 1
    calc J1 * Am * J1⁻¹ * (J1 * Ai * J1⁻¹) = J1 * Am * (J1⁻¹ * J1) * Ai * J1⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hJJ', Matrix.mul_one, Matrix.mul_assoc J1, hAAi, Matrix.mul_one, hJJ]
  have hBiB : Bi * B = 1 := mul_eq_one_comm.mp hBBi
  have hU1 : Bᵀ * J1 * Am = J1 := by
    calc Bᵀ * J1 * Am = J1 * Ai * (J1⁻¹ * J1) * Am := by simp only [B, transpose_transpose, Matrix.mul_assoc]
      _ = J1 := by rw [hJJ', Matrix.mul_one, Matrix.mul_assoc, hAiA, Matrix.mul_one]
  have hU2 : Amᵀ * J1ᵀ * B = J1ᵀ := by
    have : Amᵀ * J1ᵀ * B = (Bᵀ * J1 * Am)ᵀ := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [this, hU1]

  choose mk hmk using hsur
  set gm : Matrix (Fin n) (Fin n) ((Fv F v) ⊗[F] E) := Matrix.of fun i j => mk (Am i j) (B i j)
  set gi : Matrix (Fin n) (Fin n) ((Fv F v) ⊗[F] E) := Matrix.of fun i j => mk (Ai i j) (Bi i j)
  have hg1 : gm.map π₁ = Am := by ext i j; simp [gm, (hmk _ _).1]
  have hg2 : gm.map π₂ = B := by ext i j; simp [gm, (hmk _ _).2]
  have hgi1 : gi.map π₁ = Ai := by ext i j; simp [gi, (hmk _ _).1]
  have hgi2 : gi.map π₂ = Bi := by ext i j; simp [gi, (hmk _ _).2]
  have hone1 : (1 : Matrix (Fin n) (Fin n) ((Fv F v) ⊗[F] E)).map π₁ = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  have hone2 : (1 : Matrix (Fin n) (Fin n) ((Fv F v) ⊗[F] E)).map π₂ = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  have hm1 : gm * gi = 1 := mat_ext π₁ π₂ hinj _ _ (by rw [Matrix.map_mul, hg1, hgi1, hAAi, hone1])
    (by rw [Matrix.map_mul, hg2, hgi2, hBBi, hone2])
  have hm2 : gi * gm = 1 := mat_ext π₁ π₂ hinj _ _ (by rw [Matrix.map_mul, hg1, hgi1, hAiA, hone1])
    (by rw [Matrix.map_mul, hg2, hgi2, hBiB, hone2])
  set u : GL (Fin n) ((Fv F v) ⊗[F] E) := ⟨gm, gi, hm1, hm2⟩
  have hcT1 : (Formalism.UG.cT (sigR (Fv F v) σ) gm).map π₁ = Bᵀ := by
    ext i j; simp [Formalism.UG.cT, hσ1, ← hg2]
  have hcT2 : (Formalism.UG.cT (sigR (Fv F v) σ) gm).map π₂ = Amᵀ := by
    ext i j; simp [Formalism.UG.cT, hσ2, ← hg1]
  have hu : u ∈ HR (Fv F v) σ J := by
    show Formalism.UG.cT (sigR (Fv F v) σ) gm * JR (F := F) (Fv F v) J * gm = JR (F := F) (Fv F v) J
    apply mat_ext π₁ π₂ hinj
    · rw [Matrix.map_mul, Matrix.map_mul, hcT1, hg1, ← hJ1, hU1]
    · rw [Matrix.map_mul, Matrix.map_mul, hcT2, hg2, hJ2, hU2]
  refine ⟨⟨u, hu⟩, ?_⟩
  have hmul : ∀ w : Fin n → (Fv F v) ⊗[F] E, (⟨u, hu⟩ : HA (Fv F v) σ J) • (fun _ : Fin 1 => w) = fun _ => gm *ᵥ w :=
    fun _ => rfl

  have hB2 : ∀ j, B *ᵥ x2 j = y2 j := by
    intro j
    have hdot : y2 j ᵥ* J1 ᵥ* Am = x2 j ᵥ* J1 := by
      apply eq_of_dot
      intro w
      have e := hAη j w
      simp only [dl_apply, ← hAm] at e
      rw [← dotProduct_mulVec, e]
    calc B *ᵥ x2 j = x2 j ᵥ* J1 ᵥ* Ai ᵥ* J1⁻¹ := by
          simp only [B, mulVec_transpose, vecMul_vecMul]
      _ = y2 j ᵥ* J1 ᵥ* Am ᵥ* Ai ᵥ* J1⁻¹ := by rw [hdot]
      _ = y2 j := by
          simp only [vecMul_vecMul, Matrix.mul_assoc, hAAi, Matrix.mul_one, hJJ, vecMul_one]
  funext j
  show gm *ᵥ X j = Y j
  funext i
  apply hinj
  · rw [map_mulVec, hg1]
    show (Am *ᵥ x1 j) i = y1 j i
    rw [hAm, hAx]
  · rw [map_mulVec, hg2]
    show (B *ᵥ x2 j) i = y2 j i
    rw [hB2]
end Formalism.L2.SG.Pf.NcS.LT.WSp
