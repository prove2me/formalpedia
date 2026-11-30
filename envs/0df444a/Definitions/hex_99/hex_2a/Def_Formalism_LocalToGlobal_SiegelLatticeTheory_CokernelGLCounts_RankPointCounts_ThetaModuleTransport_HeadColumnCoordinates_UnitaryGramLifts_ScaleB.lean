-- Prove2me | Definitions.hex_99.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_ScaleB
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_ScaleB
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T22:56:00.412991+00:00
-- url     : https://prove2.me/theorems/992a5c6f-5412-46ad-863e-6b34259a3003
-- title:
--   Scale B
-- statement:
--   Definitions and structural lemmas for Scale B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/ScaleB.lean

import Definitions.hex_da.hex_7d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_LiftMemHead
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
open Formalism.L2.SG.LocalCountModules.LocCntCommon
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
section ScaleIso
variable {R : Type} [CommRing R] {r : ℕ}
theorem isoMbeTransport_inv {Z₁ Z₂ Z₁' Z₂' : Matrix (Fin (r + 1)) (Fin (r + 1)) R}
    (e₁ : MbMod Z₁ ≃ₗ[R] MbMod Z₁') (e₂ : MbMod Z₂ ≃ₗ[R] MbMod Z₂') (s t v : R) (hs : IsUnit s) (hv : IsUnit v)
    (hb₁ : e₁ (s • bCls Z₁ + t • eCl Z₁) = bCls Z₁') (hb₂ : e₂ (s • bCls Z₂ + t • eCl Z₂) = bCls Z₂')
    (he₁ : e₁ (v • eCl Z₁) = eCl Z₁') (he₂ : e₂ (v • eCl Z₂) = eCl Z₂') (φ : MbMod Z₁' ≃ₗ[R] MbMod Z₂')
    (hφb : φ (bCls Z₁') = bCls Z₂') (hφe : φ (eCl Z₁') = eCl Z₂') :
    φ (e₁ (bCls Z₁)) = e₂ (bCls Z₂) ∧ φ (e₁ (eCl Z₁)) = e₂ (eCl Z₂) := by
  have he : φ (e₁ (eCl Z₁)) = e₂ (eCl Z₂) := by
    obtain ⟨w, hw⟩ := hv.exists_left_inv
    have k₁ : e₁ (eCl Z₁) = w • eCl Z₁' := by rw [← he₁, map_smul, smul_smul, hw, one_smul]
    have k₂ : e₂ (eCl Z₂) = w • eCl Z₂' := by rw [← he₂, map_smul, smul_smul, hw, one_smul]
    rw [k₁, map_smul, hφe, k₂]
  refine ⟨?_, he⟩
  obtain ⟨w, hw⟩ := hs.exists_left_inv
  have k2 : ∀ x y : MbMod Z₂', s • x = s • y → x = y := fun x y h => by
    rw [← one_smul R x, ← one_smul R y, ← hw, mul_smul, mul_smul, h]
  apply k2
  have h0 : φ (e₁ (s • bCls Z₁ + t • eCl Z₁)) = e₂ (s • bCls Z₂ + t • eCl Z₂) := by rw [hb₁, hb₂]; exact hφb
  simp only [map_add, map_smul, he] at h0
  exact add_right_cancel h0
def isoMbeTransport {Z₁ Z₂ Z₁' Z₂' : Matrix (Fin (r + 1)) (Fin (r + 1)) R}
    (e₁ : MbMod Z₁ ≃ₗ[R] MbMod Z₁') (e₂ : MbMod Z₂ ≃ₗ[R] MbMod Z₂') (s t v : R) (hs : IsUnit s) (hv : IsUnit v)
    (hb₁ : e₁ (s • bCls Z₁ + t • eCl Z₁) = bCls Z₁') (hb₂ : e₂ (s • bCls Z₂ + t • eCl Z₂) = bCls Z₂')
    (he₁ : e₁ (v • eCl Z₁) = eCl Z₁') (he₂ : e₂ (v • eCl Z₂) = eCl Z₂') : IsoMbe Z₁ Z₂ ≃ IsoMbe Z₁' Z₂' where
  toFun γ := ⟨(e₁.symm.trans γ.1).trans e₂, by
      have h1 : e₁.symm (bCls Z₁') = s • bCls Z₁ + t • eCl Z₁ := by rw [← hb₁, LinearEquiv.symm_apply_apply]
      simp only [LinearEquiv.trans_apply, h1, map_add, map_smul, γ.2.1, γ.2.2, hb₂],
    by
      have h1 : e₁.symm (eCl Z₁') = v • eCl Z₁ := by rw [← he₁, LinearEquiv.symm_apply_apply]
      simp only [LinearEquiv.trans_apply, h1, map_smul, γ.2.2, he₂]⟩
  invFun γ := ⟨(e₁.trans γ.1).trans e₂.symm, by
      simp only [LinearEquiv.trans_apply,
        (isoMbeTransport_inv e₁ e₂ s t v hs hv hb₁ hb₂ he₁ he₂ γ.1 γ.2.1 γ.2.2).1, LinearEquiv.symm_apply_apply],
    by
      simp only [LinearEquiv.trans_apply,
        (isoMbeTransport_inv e₁ e₂ s t v hs hv hb₁ hb₂ he₁ he₂ γ.1 γ.2.1 γ.2.2).2, LinearEquiv.symm_apply_apply]⟩
  left_inv γ := by apply Subtype.ext; ext x; simp
  right_inv γ := by apply Subtype.ext; ext x; simp
def dlast (r : ℕ) (δ : R) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  Matrix.diagonal fun i => if i = Fin.last r then δ else 1
theorem headCols_eq_of (Z Z' : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (h : ∀ i (a : Fin r), Z' i a.castSucc = Z i a.castSucc) : headCols Z' = headCols Z := by
  unfold headCols; congr 2; funext a; funext i; exact h i a
def mbEqv (Z Z' : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (h : ∀ i (a : Fin r), Z' i a.castSucc = Z i a.castSucc) :
    MbMod Z ≃ₗ[R] MbMod Z' :=
  Submodule.quotEquivOfEq _ _ (headCols_eq_of Z Z' h).symm
def mbRowEqv (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (D Dinv : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (h1 : D * Dinv = 1) (h2 : Dinv * D = 1) : MbMod Z ≃ₗ[R] MbMod (D * Z) :=
  Submodule.Quotient.equiv (headCols Z) (headCols (D * Z))
    { toFun := D.mulVec, invFun := Dinv.mulVec,
      map_add' := Matrix.mulVec_add D, map_smul' := fun c v => by simp [Matrix.mulVec_smul],
      left_inv := fun v => by simp [Matrix.mulVec_mulVec, h2],
      right_inv := fun v => by simp [Matrix.mulVec_mulVec, h1] }
    (by
      unfold headCols
      rw [Submodule.map_span]
      congr 1
      ext x
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        exact ⟨a, by funext i; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]⟩
      · rintro ⟨a, rfl⟩
        exact ⟨_, ⟨a, rfl⟩, by funext i; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]⟩)
end ScaleIso
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork


