-- Prove2me | Definitions.hex_50.hex_73.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_ProjPSurjective
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_ProjPSurjective
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T23:20:12.993219+00:00
-- url     : https://prove2.me/theorems/50733b14-4b16-5533-8f15-c7e4c4df638b
-- title:
--   Proj PSurjective
-- statement:
--   Definitions and structural lemmas for Proj PSurjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormPairAlgebra/ProjPSurjective.lean

import Definitions.hex_ee.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_BRawHeadColsRight
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_65.hex_c0.Thm_Formalism_FourierDecayAlt_P_A5x3_mk_eq_zero
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_2f.hex_e5.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_bLin_apply
import Theorems.hex_1d.hex_45.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_bRaw_add_right
import Theorems.hex_7d.hex_90.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_bRaw_cjT
import Theorems.hex_8b.hex_62.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_bRaw_headCols_right
import Theorems.hex_41.hex_54.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_bRaw_mem_of_mk
import Theorems.hex_19.hex_e6.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_bRaw_mulVec
import Theorems.hex_ee.hex_68.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_bRaw_smul_right
import Theorems.hex_c9.hex_98.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_cjT_mulVec_coe
import Theorems.hex_ef.hex_3a.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_cj_bRaw_single
import Theorems.hex_82.hex_61.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_lamS_headCols
import Theorems.hex_8f.hex_c9.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_mem_headCols
import Theorems.hex_c1.hex_89.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_sum_smul_single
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
open Formalism.L2.SG.LocalCountModules.LocCntCommon Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
namespace Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}
theorem mk_sum_smul (p : Submodule O (Fin (r + 1) → O)) (c : Fin (r + 1) → O)
    (v : Fin (r + 1) → Fin (r + 1) → O) :
    (Submodule.Quotient.mk (∑ a, c a • v a) : (Fin (r + 1) → O) ⧸ p) =
      ∑ a, c a • Submodule.Quotient.mk (v a) := by
  change p.mkQ (∑ a, c a • v a) = ∑ a, c a • p.mkQ (v a)
  rw [map_sum]
  simp only [LinearMap.map_smul]
theorem bRaw_sum (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O) (y' : Fin (r + 1) → O)
    (c : Fin (r + 1) → O) (v : Fin (r + 1) → Fin (r + 1) → O) :
    bRaw O cj Z (∑ a, c a • v a) y' = ∑ a, (c a : E) * bRaw O cj Z (v a) y' := by
  rw [← bLin_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [LinearMap.map_smul, bLin_apply, Subring.smul_def, smul_eq_mul]
section Adj
variable {Z₁ Z₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) O}
def uLift (γ : MbMod Z₁ ≃ₗ[O] MbMod Z₂) (a : Fin (r + 1)) : Fin (r + 1) → O :=
  if a = Fin.last r then Pi.single (Fin.last r) 1
  else Classical.choose (Submodule.Quotient.mk_surjective _
    (γ.symm (Submodule.Quotient.mk (Pi.single a 1) : MbMod Z₂)))
theorem uLift_last (γ : MbMod Z₁ ≃ₗ[O] MbMod Z₂) : uLift O γ (Fin.last r) = Pi.single (Fin.last r) 1 := by
  simp [uLift]
theorem uLift_spec (γ : MbMod Z₁ ≃ₗ[O] MbMod Z₂) (he : γ (eCl Z₁) = eCl Z₂) (a : Fin (r + 1)) :
    γ (Submodule.Quotient.mk (uLift O γ a)) = (Submodule.Quotient.mk (Pi.single a 1) : MbMod Z₂) := by
  unfold uLift
  split_ifs with h
  · subst h; exact he
  · rw [Classical.choose_spec (Submodule.Quotient.mk_surjective _
      (γ.symm (Submodule.Quotient.mk (Pi.single a 1) : MbMod Z₂)))]
    exact γ.apply_symm_apply _
theorem gam_sum (γ : MbMod Z₁ ≃ₗ[O] MbMod Z₂) (he : γ (eCl Z₁) = eCl Z₂) (c : Fin (r + 1) → O) :
    γ (Submodule.Quotient.mk (∑ a, c a • uLift O γ a)) = (Submodule.Quotient.mk c : MbMod Z₂) := by
  rw [mk_sum_smul, map_sum]
  simp only [map_smul, uLift_spec O γ he]
  rw [← mk_sum_smul, sum_smul_single]
def adjW (γ : MbMod Z₁ ≃ₗ[O] MbMod Z₂) (y' : Fin (r + 1) → O) (a : Fin (r + 1)) : E :=
  cj (bRaw O cj Z₁ (uLift O γ a) y')
def adjVal (γ : MbMod Z₁ ≃ₗ[O] MbMod Z₂) (y' : Fin (r + 1) → O) (b : Fin (r + 1)) : E :=
  ∑ a, cj ((Z₂.map O.subtype) a b) * adjW O cj γ y' a
theorem adjVal_mem (hO : ∀ x ∈ O, cj x ∈ O) (hu₁ : IsUnit (Z₁.map O.subtype).det)
    (γ : MbMod Z₁ ≃ₗ[O] MbMod Z₂) (hb : γ (bCls Z₁) = bCls Z₂) (he : γ (eCl Z₁) = eCl Z₂)
    (y' : Fin (r + 1) → O) (b : Fin (r + 1)) : adjVal O cj γ y' b ∈ O := by
  have hcol : γ (Submodule.Quotient.mk (∑ a, Z₂ a b • uLift O γ a)) =
      (Submodule.Quotient.mk (fun i => Z₂ i b) : MbMod Z₂) := gam_sum O γ he (fun a => Z₂ a b)
  have hcls : ∃ c : O, (Submodule.Quotient.mk (fun i => Z₂ i b) : MbMod Z₂) = c • bCls Z₂ := by
    by_cases hbl : b = Fin.last r
    · subst hbl
      exact ⟨1, by rw [one_smul]; rfl⟩
    · refine ⟨0, ?_⟩
      rw [zero_smul, Submodule.Quotient.mk_eq_zero]
      apply Submodule.subset_span
      refine ⟨b.castPred hbl, ?_⟩
      simp
  obtain ⟨c, hc⟩ := hcls
  have hmk : (Submodule.Quotient.mk (∑ a, Z₂ a b • uLift O γ a) : MbMod Z₁) = c • bCls Z₁ := by
    apply γ.injective
    rw [hcol, hc, LinearEquiv.map_smul, hb]
  have hmem := bRaw_mem_of_mk O cj hO Z₁ hu₁ hmk y'
  rw [bRaw_sum] at hmem
  have hval : adjVal O cj γ y' b = cj (∑ a, (Z₂ a b : E) * bRaw O cj Z₁ (uLift O γ a) y') := by
    simp [adjVal, adjW, map_sum, map_mul, Matrix.map_apply]
  rw [hval]
  exact hO _ hmem
def adjV (hO : ∀ x ∈ O, cj x ∈ O) (hu₁ : IsUnit (Z₁.map O.subtype).det)
    (γ : MbMod Z₁ ≃ₗ[O] MbMod Z₂) (hb : γ (bCls Z₁) = bCls Z₂) (he : γ (eCl Z₁) = eCl Z₂)
    (y' : Fin (r + 1) → O) : Fin (r + 1) → O :=
  fun b => ⟨adjVal O cj γ y' b, adjVal_mem O cj hO hu₁ γ hb he y' b⟩
variable (hcj : ∀ x, cj (cj x) = x) (hO : ∀ x ∈ O, cj x ∈ O)
  (hu₁ : IsUnit (Z₁.map O.subtype).det) (hu₂ : IsUnit (Z₂.map O.subtype).det)
include hcj hO hu₁ hu₂
theorem mulVec_mem_headCols_of_last_eq_zero {R : Type} [CommRing R] {k : ℕ}
    (Z : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (w : Fin (k + 1) → R) (hw : w (Fin.last k) = 0) :
    Z.mulVec w ∈ headCols Z := by
  have hsum : Z.mulVec w = ∑ a : Fin k, w a.castSucc • (fun i => Z i a.castSucc) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hw, mul_zero, add_zero,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [hsum]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
theorem adjV_headCols (γ : MbMod Z₁ ≃ₗ[O] MbMod Z₂) (hb : γ (bCls Z₁) = bCls Z₂)
    (he : γ (eCl Z₁) = eCl Z₂) {y' : Fin (r + 1) → O} (hy : y' ∈ headCols (cjT O cj hO Z₁)) :
    adjV O cj hO hu₁ γ hb he y' ∈ headCols (cjT O cj hO Z₂) := by
  have hw : ∀ a, adjW O cj γ y' a ∈ O := fun a => hO _ (bRaw_headCols_right O cj hcj hO Z₁ hu₁ _ hy)
  let w : Fin (r + 1) → O := fun a => ⟨adjW O cj γ y' a, hw a⟩
  have hlast : w (Fin.last r) = 0 := by
    apply Subtype.ext
    show adjW O cj γ y' (Fin.last r) = 0
    rw [adjW, uLift_last, cj_bRaw_single O cj hcj, lamS_headCols O cj hO Z₁ hu₁ hy]
  have heq : adjV O cj hO hu₁ γ hb he y' = (cjT O cj hO Z₂).mulVec w := by
    funext b
    apply Subtype.ext
    rw [cjT_mulVec_coe]
    rfl
  rw [heq]
  exact mulVec_mem_headCols_of_last_eq_zero (O := O) (cj := cj) (hcj := hcj) (hO := hO) (hu₁ := hu₁) (hu₂ := hu₂)
    (Z := cjT O cj hO Z₂) (w := w) (hw := hlast)
def adjL (γ : MbMod Z₁ ≃ₗ[O] MbMod Z₂) (hb : γ (bCls Z₁) = bCls Z₂) (he : γ (eCl Z₁) = eCl Z₂) :
    (Fin (r + 1) → O) →ₗ[O] (Fin (r + 1) → O) where
  toFun := adjV O cj hO hu₁ γ hb he
  map_add' y' z' := by
    funext b
    apply Subtype.ext
    simp [adjV, adjVal, adjW, bRaw_add_right, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' c y' := by
    funext b
    apply Subtype.ext
    simp [adjV, adjVal, adjW, bRaw_smul_right, map_mul, hcj, Finset.mul_sum, mul_left_comm]
def adjQ (γ : MbMod Z₁ ≃ₗ[O] MbMod Z₂) (hb : γ (bCls Z₁) = bCls Z₂) (he : γ (eCl Z₁) = eCl Z₂) :
    MbMod (cjT O cj hO Z₁) →ₗ[O] MbMod (cjT O cj hO Z₂) :=
  (headCols (cjT O cj hO Z₁)).liftQ
    ((headCols (cjT O cj hO Z₂)).mkQ ∘ₗ adjL O cj hcj hO hu₁ γ hb he)
    (fun y' hy => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact adjV_headCols O cj hcj hO hu₁ hu₂ γ hb he hy)
theorem adjV_comp (γ : MbMod Z₁ ≃ₗ[O] MbMod Z₂) (hb : γ (bCls Z₁) = bCls Z₂)
    (he : γ (eCl Z₁) = eCl Z₂) (δ : MbMod Z₂ ≃ₗ[O] MbMod Z₁) (hb' : δ (bCls Z₂) = bCls Z₁)
    (he' : δ (eCl Z₂) = eCl Z₁) (hδ : ∀ m, δ (γ m) = m) (y' : Fin (r + 1) → O) :
    (Submodule.Quotient.mk (adjV O cj hO hu₂ δ hb' he' (adjV O cj hO hu₁ γ hb he y')) :
      MbMod (cjT O cj hO Z₁)) = Submodule.Quotient.mk y' := by
  set x := adjV O cj hO hu₁ γ hb he y' with hx
  have hA1 : ∀ y : Fin (r + 1) → O, bRaw O cj Z₂ y x = bRaw O cj Z₁ (∑ a, y a • uLift O γ a) y' := by
    intro y
    rw [bRaw_cjT O cj hcj Z₂ hu₂ y _ (adjW O cj γ y') (fun b => rfl), bRaw_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [adjW, hcj, mul_comm]
  have hB : ∀ a, (Submodule.Quotient.mk (∑ c, uLift O δ a c • uLift O γ c) : MbMod Z₁) =
      Submodule.Quotient.mk (Pi.single a 1) := by
    intro a
    rw [← hδ (Submodule.Quotient.mk _), gam_sum O γ he, uLift_spec O δ he' a]
  have hC : ∀ a, ∃ n : Fin (r + 1) → O, (a = Fin.last r → n = 0) ∧
      (∑ c, uLift O δ a c • uLift O γ c) = Pi.single a 1 + Z₁.mulVec n := by
    intro a
    by_cases ha : a = Fin.last r
    · subst ha
      refine ⟨0, fun _ => rfl, ?_⟩
      rw [Matrix.mulVec_zero, add_zero, uLift_last]
      simp [Pi.single_apply, uLift_last]
    · have hm : (∑ c, uLift O δ a c • uLift O γ c) - Pi.single a 1 ∈ headCols Z₁ := by
        rw [← Submodule.Quotient.eq]
        exact hB a
      obtain ⟨n, -, hn⟩ := mem_headCols hm
      exact ⟨n, fun h => absurd h ha, by rw [← hn]; abel⟩
  choose n hn0 hn using hC
  have hE : ∀ b, ∑ a, cj ((Z₁.map O.subtype) a b) * cj (bRaw O cj Z₁ (Pi.single a 1) y') = (y' b : E) := by
    intro b
    have hinv : (Z₁.map O.subtype)⁻¹ * (Z₁.map O.subtype) = 1 :=
      Matrix.nonsing_inv_mul _ hu₁
    have hcol : ∀ a j, ((Z₁.map O.subtype)⁻¹.mulVec fun i => (((Pi.single a (1 : O) : Fin (r + 1) → O) i : O) : E)) j =
        (Z₁.map O.subtype)⁻¹ j a := by
      intro a j
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single a]
      · simp
      · intro i _ hi
        simp [Pi.single_apply, hi]
      · simp
    have hj : ∀ j, ∑ a, cj ((Z₁.map O.subtype) a b) * ((y' j : E) * cj ((Z₁.map O.subtype)⁻¹ j a)) =
        (y' j : E) * cj (((Z₁.map O.subtype)⁻¹ * (Z₁.map O.subtype)) j b) := by
      intro j
      rw [Matrix.mul_apply, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul]
      ring
    simp only [bRaw, hcol, map_sum, map_mul, hcj]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [hj, hinv, Matrix.one_apply]
    rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj'
      simp [hj']
    · simp
  let m : Fin (r + 1) → O := fun a => ⟨cj (∑ j, cj (y' j : E) * (n a j : E)),
    hO _ (O.sum_mem fun j _ => O.mul_mem (hO _ (y' j).2) (n a j).2)⟩
  have hmlast : m (Fin.last r) = 0 := by
    apply Subtype.ext
    simp [m, hn0 (Fin.last r) rfl]
  have hdiff : adjV O cj hO hu₂ δ hb' he' x - y' = (cjT O cj hO Z₁).mulVec m := by
    funext b
    apply Subtype.ext
    rw [Pi.sub_apply, AddSubgroupClass.coe_sub, cjT_mulVec_coe, ← hE b]
    show adjVal O cj δ x b - _ = _
    rw [adjVal, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [adjW, hA1, hn a, bRaw_add_left, bRaw_mulVec O cj Z₁ hu₁, map_add]
    simp only [m]
    ring
  rw [Submodule.Quotient.eq, hdiff]
  exact mulVec_mem_headCols_of_last_eq_zero (O := O) (cj := cj) (hcj := hcj) (hO := hO) (hu₁ := hu₁) (hu₂ := hu₂)
    (Z := cjT O cj hO Z₁) (w := m) (hw := hmlast)
def adjEquiv (γ : MbMod Z₁ ≃ₗ[O] MbMod Z₂) (hb : γ (bCls Z₁) = bCls Z₂) (he : γ (eCl Z₁) = eCl Z₂) :
    MbMod (cjT O cj hO Z₁) ≃ₗ[O] MbMod (cjT O cj hO Z₂) :=
  have hb' : γ.symm (bCls Z₂) = bCls Z₁ := by rw [LinearEquiv.symm_apply_eq]; exact hb.symm
  have he' : γ.symm (eCl Z₂) = eCl Z₁ := by rw [LinearEquiv.symm_apply_eq]; exact he.symm
  LinearEquiv.ofLinear (adjQ O cj hcj hO hu₁ hu₂ γ hb he) (adjQ O cj hcj hO hu₂ hu₁ γ.symm hb' he')
    (by
      refine LinearMap.ext fun m => ?_
      obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective _ m
      exact adjV_comp O cj hcj hO hu₂ hu₁ γ.symm hb' he' γ hb he (fun m => γ.apply_symm_apply m) y')
    (by
      refine LinearMap.ext fun m => ?_
      obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective _ m
      exact adjV_comp O cj hcj hO hu₁ hu₂ γ hb he γ.symm hb' he' (fun m => γ.symm_apply_apply m) y')
end Adj
def StepAdjG : Prop :=
  ∀ (E : Type) [CommRing E] (O : Subring E) (cj : E →+* E), (∀ x, cj (cj x) = x) →
    ∀ (hO : ∀ x ∈ O, cj x ∈ O) (r : ℕ) (Z₁ Z₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) O),
    IsUnit (Z₁.map O.subtype).det → IsUnit (Z₂.map O.subtype).det →
    Function.Surjective (projP O cj hO Z₁ Z₂)
end Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear


