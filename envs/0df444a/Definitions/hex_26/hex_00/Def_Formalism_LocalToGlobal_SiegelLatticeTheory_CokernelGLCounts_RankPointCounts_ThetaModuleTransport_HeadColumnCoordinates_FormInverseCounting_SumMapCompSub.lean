-- Prove2me | Definitions.hex_26.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_SumMapCompSub
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_SumMapCompSub
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T23:58:20.783547+00:00
-- url     : https://prove2.me/theorems/26001f68-d71f-5117-97fe-3cb168dd0e36
-- title:
--   Sum Map Comp Sub
-- statement:
--   Definitions and structural lemmas for Sum Map Comp Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/SumMapCompSub.lean

import Definitions.hex_7d.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_FormCAddRight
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
import Theorems.hex_d9.hex_1c.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_mem_relC_iff
import Theorems.hex_dd.hex_8e.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_mem_relC_of_K
import Theorems.hex_1f.hex_d6.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_mem_relC_of_mk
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
namespace Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}
def liftOf {Z Z' : Matrix (Fin (r + 1)) (Fin (r + 1)) O} (f : MbMod Z →ₗ[O] MbMod Z') :
    (Fin (r + 1) → O) →ₗ[O] (Fin (r + 1) → O) :=
  (Module.projective_lifting_property (headCols Z').mkQ (f ∘ₗ (headCols Z).mkQ)
    (Submodule.mkQ_surjective _)).choose
theorem liftOf_spec {Z Z' : Matrix (Fin (r + 1)) (Fin (r + 1)) O} (f : MbMod Z →ₗ[O] MbMod Z')
    (y : Fin (r + 1) → O) :
    (Submodule.Quotient.mk (liftOf O f y) : MbMod Z') = f (Submodule.Quotient.mk y) := LinearMap.congr_fun (Module.projective_lifting_property (headCols Z').mkQ (f ∘ₗ (headCols Z).mkQ)
    (Submodule.mkQ_surjective _)).choose_spec y
def sumMap (g gs : (Fin (r + 1) → O) →ₗ[O] (Fin (r + 1) → O)) : (Ix r → O) →ₗ[O] (Ix r → O) where
  toFun Y := Sum.elim (g fun j => Y (Sum.inl j)) (gs fun j => Y (Sum.inr j))
  map_add' Y W := by
    have h1 : (fun j => (Y + W) (Sum.inl j)) = (fun j => Y (Sum.inl j)) + (fun j => W (Sum.inl j)) := rfl
    have h2 : (fun j => (Y + W) (Sum.inr j)) = (fun j => Y (Sum.inr j)) + (fun j => W (Sum.inr j)) := rfl
    rw [h1, h2, map_add, map_add]
    funext i; cases i <;> rfl
  map_smul' c Y := by
    have h1 : (fun j => (c • Y) (Sum.inl j)) = c • (fun j => Y (Sum.inl j)) := rfl
    have h2 : (fun j => (c • Y) (Sum.inr j)) = c • (fun j => Y (Sum.inr j)) := rfl
    rw [h1, h2, map_smul, map_smul]
    funext i; cases i <;> rfl
theorem sumMap_apply (g gs : (Fin (r + 1) → O) →ₗ[O] (Fin (r + 1) → O)) (Y : Ix r → O) :
    sumMap O g gs Y = Sum.elim (g fun j => Y (Sum.inl j)) (gs fun j => Y (Sum.inr j)) := rfl
variable (hO : ∀ x ∈ O, cj x ∈ O) (t t' : O)
variable {Z₁ Z₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) O}
theorem mk_gen (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O) (c₂ : Fin (r + 1) → O) (s : O) :
    (Submodule.Quotient.mk (Z.mulVec c₂ - s • Pi.single (Fin.last r) 1) : MbMod Z) =
      c₂ (Fin.last r) • bCls Z - s • eCl Z := by
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul]
  congr 1
  unfold bCls
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  have hsum : Z.mulVec c₂ - c₂ (Fin.last r) • (fun i => Z i (Fin.last r)) =
      ∑ a : Fin r, c₂ a.castSucc • (fun i => Z i a.castSucc) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [Fin.sum_univ_castSucc]
    simp only [mul_comm]
    ring
  rw [hsum]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
theorem sumMap_le (γ : MbMod Z₁ →ₗ[O] MbMod Z₂)
    (γs : MbMod (cjT O cj hO Z₁) →ₗ[O] MbMod (cjT O cj hO Z₂))
    (hb : γ (bCls Z₁) = bCls Z₂) (he : γ (eCl Z₁) = eCl Z₂)
    (hbs : γs (bCls (cjT O cj hO Z₁)) = bCls (cjT O cj hO Z₂))
    (hes : γs (eCl (cjT O cj hO Z₁)) = eCl (cjT O cj hO Z₂)) :
    relC O cj (Z₁.map O.subtype) t t' ≤
      (relC O cj (Z₂.map O.subtype) t t').comap (sumMap O (liftOf O γ) (liftOf O γs)) := by
  intro Y hY
  rw [Submodule.mem_comap, sumMap_apply]
  obtain ⟨c₁, c₂, h1, h2⟩ := (mem_relC_iff O cj hO Z₁ t t' Y).1 hY
  refine mem_relC_of_mk O cj hO Z₂ t t' _ _ (c₂ (Fin.last r)) (c₁ (Fin.last r)) ?_ ?_
  · rw [liftOf_spec, h1, mk_gen, map_sub, map_smul, map_smul, hb, he]
  · rw [liftOf_spec, h2, mk_gen, map_sub, map_smul, map_smul, hbs, hes]
theorem sumMap_comp_sub (g gs g' gs' : (Fin (r + 1) → O) →ₗ[O] (Fin (r + 1) → O)) (Y : Ix r → O) :
    sumMap O g gs (sumMap O g' gs' Y) - Y =
      Sum.elim (g (g' fun j => Y (Sum.inl j)) - fun j => Y (Sum.inl j))
        (gs (gs' fun j => Y (Sum.inr j)) - fun j => Y (Sum.inr j)) := by
  funext i
  cases i <;> rfl
def thetaOf (hO : ∀ x ∈ O, cj x ∈ O) (t t' : O) (γ : MbMod Z₁ ≃ₗ[O] MbMod Z₂)
    (γs : MbMod (cjT O cj hO Z₁) ≃ₗ[O] MbMod (cjT O cj hO Z₂))
    (hb : γ (bCls Z₁) = bCls Z₂) (he : γ (eCl Z₁) = eCl Z₂)
    (hbs : γs (bCls (cjT O cj hO Z₁)) = bCls (cjT O cj hO Z₂))
    (hes : γs (eCl (cjT O cj hO Z₁)) = eCl (cjT O cj hO Z₂)) :
    DDc O cj (Z₁.map O.subtype) t t' ≃ₗ[O] DDc O cj (Z₂.map O.subtype) t t' :=
  LinearEquiv.ofLinear
    ((relC O cj (Z₁.map O.subtype) t t').mapQ _ (sumMap O (liftOf O γ.toLinearMap) (liftOf O γs.toLinearMap))
      (sumMap_le O cj hO t t' γ.toLinearMap γs.toLinearMap hb he hbs hes))
    ((relC O cj (Z₂.map O.subtype) t t').mapQ _
      (sumMap O (liftOf O γ.symm.toLinearMap) (liftOf O γs.symm.toLinearMap))
      (sumMap_le O cj hO t t' γ.symm.toLinearMap γs.symm.toLinearMap
        (by rw [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_eq, hb])
        (by rw [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_eq, he])
        (by rw [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_eq, hbs])
        (by rw [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_eq, hes])))
    (by
      refine LinearMap.ext fun m => ?_
      obtain ⟨Y, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      simp only [LinearMap.comp_apply, Submodule.mapQ_apply, LinearMap.id_apply]
      rw [Submodule.Quotient.eq, sumMap_comp_sub]
      apply mem_relC_of_K
      · rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, liftOf_spec, liftOf_spec,
          sub_eq_zero]
        exact γ.apply_symm_apply _
      · rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, liftOf_spec, liftOf_spec,
          sub_eq_zero]
        exact γs.apply_symm_apply _)
    (by
      refine LinearMap.ext fun m => ?_
      obtain ⟨Y, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      simp only [LinearMap.comp_apply, Submodule.mapQ_apply, LinearMap.id_apply]
      rw [Submodule.Quotient.eq, sumMap_comp_sub]
      apply mem_relC_of_K
      · rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, liftOf_spec, liftOf_spec,
          sub_eq_zero]
        exact γ.symm_apply_apply _
      · rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, liftOf_spec, liftOf_spec,
          sub_eq_zero]
        exact γs.symm_apply_apply _)
end Formalism.L2.SG.LocalCountModules.LocCnt0LAlg


