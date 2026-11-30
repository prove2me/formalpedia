-- Prove2me | Definitions.hex_47.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_T2SpaceFiniteAdeleRingCmField
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_T2SpaceFiniteAdeleRingCmField
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T16:26:06.533051+00:00
-- url     : https://prove2.me/theorems/47ada6b6-7a88-55c3-ba45-aa3cb35c0fc4
-- title:
--   T2 Space Finite Adele Ring Cm Field
-- statement:
--   Definitions and structural lemmas for T2 Space Finite Adele Ring Cm Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/T2SpaceFiniteAdeleRingCmField.lean

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
namespace GlobalTheory.CompanionTheory.SplitTwo
section Generic
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {n : ℕ}
def matProd : Matrix (Fin n) (Fin n) (B × C) ≃+* Matrix (Fin n) (Fin n) B × Matrix (Fin n) (Fin n) C where
  toFun M := (M.map Prod.fst, M.map Prod.snd)
  invFun p := Matrix.of fun i j => (p.1 i j, p.2 i j)
  left_inv M := by ext i j <;> rfl
  right_inv p := by ext i j <;> rfl
  map_mul' M N := by
    refine Prod.ext ?_ ?_ <;> ext i j <;> simp [Matrix.mul_apply, Prod.fst_sum, Prod.snd_sum]
  map_add' M N := by
    refine Prod.ext ?_ ?_ <;> ext i j <;> simp
def matQ (q : A ≃+* (B × B) × C) : Matrix (Fin n) (Fin n) A ≃+*
    (Matrix (Fin n) (Fin n) B × Matrix (Fin n) (Fin n) B) × Matrix (Fin n) (Fin n) C :=
  (q.mapMatrix).trans (matProd.trans (RingEquiv.prodCongr matProd (RingEquiv.refl _)))
theorem matQ_apply (q : A ≃+* (B × B) × C) (M : Matrix (Fin n) (Fin n) A) :
    matQ q M = ((M.map fun x => (q x).1.1, M.map fun x => (q x).1.2), M.map fun x => (q x).2) := rfl
theorem matQ_symm_apply (q : A ≃+* (B × B) × C)
    (p : (Matrix (Fin n) (Fin n) B × Matrix (Fin n) (Fin n) B) × Matrix (Fin n) (Fin n) C) :
    (matQ q).symm p = Matrix.of fun i j => q.symm ((p.1.1 i j, p.1.2 i j), p.2 i j) := rfl
variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
def glQ (q : A ≃+* (B × B) × C) (hq : Continuous q) (hq' : Continuous q.symm) :
    GL (Fin n) A ≃ₜ* (GL (Fin n) B × GL (Fin n) B) × GL (Fin n) C where
  toMulEquiv := (Units.mapEquiv (matQ q).toMulEquiv).trans
    (MulEquiv.prodUnits.trans (MulEquiv.prodCongr MulEquiv.prodUnits (MulEquiv.refl _)))
  continuous_toFun := by
    have h : Continuous (matQ (n := n) q) := by
      simp only [funext (matQ_apply q)]
      refine Continuous.prodMk (Continuous.prodMk ?_ ?_) ?_ <;>
        exact continuous_matrix fun i j => by
          first
          | exact (continuous_fst.comp (continuous_fst.comp hq)).comp (continuous_id.matrix_elem i j)
          | exact (continuous_snd.comp (continuous_fst.comp hq)).comp (continuous_id.matrix_elem i j)
          | exact (continuous_snd.comp hq).comp (continuous_id.matrix_elem i j)
    have h1 := Continuous.units_map (matQ (n := n) q).toMulEquiv.toMonoidHom h
    exact ((Homeomorph.prodCongr Homeomorph.prodUnits (Homeomorph.refl _)).continuous.comp
      (Homeomorph.prodUnits.continuous.comp h1))
  continuous_invFun := by
    have h : Continuous (matQ (n := n) q).symm := by
      simp only [funext (matQ_symm_apply q)]
      refine continuous_matrix fun i j => hq'.comp ?_
      exact ((((continuous_fst.comp continuous_fst).matrix_elem i j).prodMk
        ((continuous_snd.comp continuous_fst).matrix_elem i j)).prodMk (continuous_snd.matrix_elem i j))
    have h1 := Continuous.units_map (matQ (n := n) q).symm.toMulEquiv.toMonoidHom h
    exact h1.comp (Homeomorph.prodUnits.symm.continuous.comp
      (Homeomorph.prodCongr Homeomorph.prodUnits (Homeomorph.refl _)).symm.continuous)
variable (q : A ≃+* (B × B) × C) (hq : Continuous q) (hq' : Continuous q.symm)
def q₁ : A →+* B := (RingHom.fst B B).comp ((RingHom.fst (B × B) C).comp q.toRingHom)
def q₂ : A →+* B := (RingHom.snd B B).comp ((RingHom.fst (B × B) C).comp q.toRingHom)
def q₃ : A →+* C := (RingHom.snd (B × B) C).comp q.toRingHom
end Generic
section Field
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable (v₁ v₂ : InfinitePlace E)
abbrev Oth : Type := {w : InfinitePlace E // w ≠ v₁ ∧ w ≠ v₂}
abbrev Rest : Type := (Oth v₁ v₂ → ℂ) × Af E
open Classical in

def glue (a b : ℂ) (c : Oth v₁ v₂ → ℂ) : Cinf E := fun w =>
  if h₁ : w = v₁ then a else if h₂ : w = v₂ then b else c ⟨w, h₁, h₂⟩
def qHom : Ad E →+* (ℂ × ℂ) × Rest v₁ v₂ :=
  ((cV v₁).prod (cV v₂)).prod ((Pi.ringHom fun w : Oth v₁ v₂ => cV w.1).prod (pFin E))
variable {v₁ v₂}
def qAd (h : v₁ ≠ v₂) : Ad E ≃+* (ℂ × ℂ) × Rest v₁ v₂ where
  toFun := qHom v₁ v₂
  invFun p := ((infEq E (glue v₁ v₂ p.1.1 p.1.2 p.2.1), p.2.2) : InfiniteAdeleRing E × Af E)
  left_inv x := by
    refine Prod.ext ?_ rfl
    have : glue v₁ v₂ (cV v₁ x) (cV v₂ x) (fun w => cV w.1 x) = pInf E x := by
      funext w
      unfold glue
      split_ifs with h₁ h₂
      · rw [h₁]; rfl
      · rw [h₂]; rfl
      · rfl
    change infEq E (glue v₁ v₂ (cV v₁ x) (cV v₂ x) (fun w => cV w.1 x)) = x.1
    rw [this]
    exact (infEq E).apply_symm_apply _
  right_inv p := by
    have hc : ∀ w, cV w (((infEq E (glue v₁ v₂ p.1.1 p.1.2 p.2.1), p.2.2) : InfiniteAdeleRing E × Af E) : Ad E) =
        glue v₁ v₂ p.1.1 p.1.2 p.2.1 w := fun w => by
      change (infEq E).symm (infEq E _) w = _
      rw [RingEquiv.symm_apply_apply]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (funext fun w => ?_) rfl)
    · change cV v₁ _ = _
      rw [hc]; simp [glue]
    · change cV v₂ _ = _
      rw [hc]; simp [glue, h.symm]
    · change cV w.1 _ = _
      rw [hc]; simp [glue, w.2.1, w.2.2]
  map_mul' := map_mul (qHom v₁ v₂)
  map_add' := map_add (qHom v₁ v₂)
variable (v₁ v₂) in

def conjRest : Rest v₁ v₂ →+* Rest v₁ v₂ :=
  RingHom.prodMap (starRingEnd (Oth v₁ v₂ → ℂ)) (conjFin (IsCMField.complexConj E).toRingEquiv)
end Field
end GlobalTheory.CompanionTheory.SplitTwo
end


