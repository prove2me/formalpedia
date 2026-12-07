-- Prove2me | solution 1 for GlobalTheory.BKLim.EtaleLimit.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:11:51.799674+00:00
-- url     : https://prove2.me/submissions/32c493b6-23a5-44c9-bbcc-ee94055fa736

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_cb.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEtaleBasisModPowStatement
import Definitions.hex_aa.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivariantMapBreuilKisinMatrixStatement
import Definitions.hex_c0.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralElementsUnitFactorizationStatement
import Definitions.hex_6a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LadicDescentStepToOE
import Definitions.hex_17.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEtaleBasisLimitLatticeTower
import Theorems.hex_1c.hex_79.Thm_GlobalTheory_BKLim_EtaleLimit_cong_iff
import Theorems.hex_47.hex_ca.Thm_GlobalTheory_BKLim_EtaleLimit_cong_mono
import Theorems.hex_71.hex_11.Thm_GlobalTheory_BKLim_EtaleLimit_isUnit_of_cong
import Theorems.hex_73.hex_1d.Thm_GlobalTheory_BKLim_EtaleLimit_mul_mem
import Theorems.hex_6e.hex_c8.Thm_GlobalTheory_BKLim_EtaleLimit_exists_lim
import Theorems.hex_16.hex_ba.Thm_GlobalTheory_BKLim_EtaleLimit_exists_inv
import Theorems.hex_4c.hex_07.Thm_GlobalTheory_BKLim_EtaleLimit_evW_mem
import Theorems.hex_c2.hex_18.Thm_GlobalTheory_BKLim_EtaleLimit_cong_symm
import Theorems.hex_ae.hex_97.Thm_P2M_GlobalTheory_BKLim_EtaleLimit_one_mem__25aea4804ab9
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_a5.hex_49.Thm_GlobalTheory_BSP_EquivOE_evW_mem
import Theorems.hex_9f.hex_41.Thm_GlobalTheory_BSP_HeightSInt_evW_mem
import Theorems.hex_cd.hex_ab.Thm_GlobalTheory_BSP_HeightSInt_exists_lim
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_0b.hex_54.Thm_GlobalTheory_T_exists_equivariantMap_breuilKisinMatrix
import Theorems.hex_2d.hex_0d.Thm_GlobalTheory_T_exists_etaleBasis_modPow
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BKLim GlobalTheory.BKLim.EtaleLimit
namespace GlobalTheory.BKLim.EtaleLimit
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (τ : Ainf l), bk.IsPer τ → ∀ (d N : ℕ) (ρ : ↥(GK K) →* GL (Fin d) ℤ_[l]) (tw : Tower ρ) (F : ∀ n, Pre bk N (tw.d' n) fun g => (tw.ρ' n g).val), ∃ T0 : Matrix (Fin d) (Fin d) (WCb l), IsUnit T0 ∧ ∀ n, ∃ (R : Matrix (Fin d) (Fin (tw.d' n)) (WCb l)) (R' : Matrix (Fin (tw.d' n)) (Fin d) (WCb l)), (∀ i j, R i j ∈ bk.OE) ∧ (∀ i j, R' i j ∈ bk.OE) ∧ (∀ i j, (l : WCb l) ^ n ∣ (zW (tw.Pi n) * (F n).T - T0 * R) i j) ∧ (∀ i j, (l : WCb l) ^ n ∣ (R * R' - (1 : Matrix (Fin d) (Fin d) (WCb l))) i j) := by
  intro l _ K bk τ hτ d N ρ tw F
  choose T R R' hTu hR hR' ha hb using fun k : ℕ =>
    GlobalTheory.T.exists_etaleBasis_modPow l K bk τ hτ N d (tw.d' (k + 1)) (k + 1) ρ (tw.ρ' (k + 1)) (F (k + 1)) (tw.Pi (k + 1)) (by omega)
      (tw.onto (k + 1))
  choose Y hY using fun k : ℕ =>
    GlobalTheory.T.exists_equivariantMap_breuilKisinMatrix l K bk τ hτ N N (tw.d' (k + 1 + 1)) (tw.d' (k + 1)) (fun g => (tw.ρ' (k + 1 + 1) g).val)
      (fun g => (tw.ρ' (k + 1) g).val) (F (k + 1 + 1)) (F (k + 1)) (tw.f (k + 1)) (fun g => tw.f_equi (k + 1) g)
  obtain ⟨U, hU⟩ : ∃ U : ℕ → Matrix (Fin d) (Fin d) (WCb l), ∀ k, U k = R k * (Y k).map bk.evW * R' (k + 1) :=
    ⟨_, fun _ => rfl⟩
  have hUm : ∀ k i j, U k i j ∈ bk.OE := fun k => by
    rw [hU k]
    exact mul_mem (mul_mem (hR k) (fun i j => evW_mem bk _)) (hR' (k + 1))
  have hUT : ∀ k i j, (l : WCb l) ^ (k + 1) ∣ (T (k + 1) - T k * U k) i j := by
    intro k
    rw [cong_iff]
    have h1 : (zW (tw.Pi (k + 1 + 1)) * (F (k + 1 + 1)).T * R' (k + 1)).map
        (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) =
        (T (k + 1)).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) :=
      (cong_iff _ _ _).1 (cong_mono (by omega) (hb (k + 1)))
    have h2 : (zW (tw.Pi (k + 1) * tw.f (k + 1))).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) =
        (zW (tw.Pi (k + 1 + 1))).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) := by
      apply (cong_iff _ _ _).1
      intro i j
      have := map_dvd (algebraMap ℤ_[l] (WCb l)) (tw.f_Pi (k + 1) i j)
      rw [map_pow, map_natCast, Matrix.sub_apply, map_sub] at this
      exact this
    have h4 : (zW (tw.Pi (k + 1)) * (F (k + 1)).T).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) =
        (T k * R k).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) := (cong_iff _ _ _).1 (ha k)
    have h3 := hY k
    rw [← h1, hU k]
    have e2 : zW (tw.Pi (k + 1) * tw.f (k + 1)) = zW (tw.Pi (k + 1)) * zW (tw.f (k + 1)) := Matrix.map_mul
    rw [e2] at h2
    calc (zW (tw.Pi (k + 1 + 1)) * (F (k + 1 + 1)).T * R' (k + 1)).map
          (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)}))
        = (zW (tw.Pi (k + 1 + 1))).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) *
          ((F (k + 1 + 1)).T * R' (k + 1)).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) := by
          simp only [Matrix.map_mul, Matrix.mul_assoc]
      _ = (zW (tw.Pi (k + 1)) * (zW (tw.f (k + 1)) * (F (k + 1 + 1)).T) * R' (k + 1)).map
          (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) := by
          rw [← h2]; simp only [Matrix.map_mul, Matrix.mul_assoc]
      _ = (zW (tw.Pi (k + 1)) * (F (k + 1)).T).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) *
          ((Y k).map bk.evW * R' (k + 1)).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) := by
          rw [← h3]; simp only [Matrix.map_mul, Matrix.mul_assoc]
      _ = (T k * (R k * (Y k).map bk.evW * R' (k + 1))).map
          (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) := by
          rw [h4]; simp only [Matrix.map_mul, Matrix.mul_assoc]
  have hUu : ∀ k, IsUnit (U k) := fun k => by
    have h := isUnit_of_cong (A := T k * U k) (hTu (k + 1)) (cong_symm (cong_mono (by omega) (hUT k)))
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at h
    exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right h)
  choose V hVm hUV using fun k => exists_inv bk (hUm k) (hUu k)
  obtain ⟨C, hC0, hCs⟩ : ∃ C : ℕ → Matrix (Fin d) (Fin d) (WCb l), C 0 = 1 ∧ ∀ k, C (k + 1) = V k * C k :=
    ⟨fun k => Nat.rec 1 (fun k Ck => V k * Ck) k, rfl, fun _ => rfl⟩
  obtain ⟨D, hD0, hDs⟩ : ∃ D : ℕ → Matrix (Fin d) (Fin d) (WCb l), D 0 = 1 ∧ ∀ k, D (k + 1) = D k * U k :=
    ⟨fun k => Nat.rec 1 (fun k Dk => Dk * U k) k, rfl, fun _ => rfl⟩
  have hCm : ∀ k i j, C k i j ∈ bk.OE := by
    intro k; induction k with
    | zero => rw [hC0]; exact one_mem' bk
    | succ k ih => rw [hCs]; exact mul_mem (hVm k) ih
  have hDm : ∀ k i j, D k i j ∈ bk.OE := by
    intro k; induction k with
    | zero => rw [hD0]; exact one_mem' bk
    | succ k ih => rw [hDs]; exact mul_mem ih (hUm k)
  have hDC : ∀ k, D k * C k = 1 := by
    intro k; induction k with
    | zero => rw [hD0, hC0, Matrix.mul_one]
    | succ k ih =>
      rw [hDs, hCs, Matrix.mul_assoc, ← Matrix.mul_assoc (U k), hUV k, Matrix.one_mul, ih]
  have hCD : ∀ k, C k * D k = 1 := fun k => mul_eq_one_comm.1 (hDC k)
  have hS : ∀ k i j, (l : WCb l) ^ (k + 1) ∣ (T (k + 1) * C (k + 1) - T k * C k) i j := by
    intro k
    rw [cong_iff, hCs]
    have h := (cong_iff _ _ _).1 (hUT k)
    calc (T (k + 1) * (V k * C k)).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)}))
        = (T (k + 1)).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) *
          (V k * C k).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) := Matrix.map_mul
      _ = (T k * (U k * V k) * C k).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) := by
          rw [h]; simp only [Matrix.map_mul, Matrix.mul_assoc]
      _ = _ := by rw [hUV k, Matrix.mul_one]
  obtain ⟨T0, hT0⟩ := exists_lim (fun k => T k * C k) hS
  refine ⟨T0, isUnit_of_cong (B := T 0 * C 0) ?_ (hT0 0), ?_⟩
  · rw [hC0, Matrix.mul_one]; exact hTu 0
  intro n
  cases n with
  | zero =>
    exact ⟨0, 0, fun _ _ => bk.OE.zero_mem, fun _ _ => bk.OE.zero_mem, fun _ _ => by rw [pow_zero]; exact one_dvd _,
      fun _ _ => by rw [pow_zero]; exact one_dvd _⟩
  | succ k =>
    refine ⟨D k * R k, R' k * C k, mul_mem (hDm k) (hR k), mul_mem (hR' k) (hCm k), ?_, ?_⟩
    · rw [cong_iff]
      have h4 := (cong_iff _ _ _).1 (ha k)
      have h5 : T0.map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) =
          (T k * C k).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) := (cong_iff _ _ _).1 (hT0 k)
      rw [h4]
      calc (T k * R k).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)}))
          = (T k * (C k * D k) * R k).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) := by
            rw [hCD k, Matrix.mul_one]
        _ = (T k * C k).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) *
            (D k * R k).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) := by
            simp only [Matrix.map_mul, Matrix.mul_assoc]
        _ = (T0 * (D k * R k)).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) := by
            rw [← h5, ← Matrix.map_mul]
    · rw [cong_iff]
      have h4 := (cong_iff _ _ _).1 (ha k)
      have h6 := (cong_iff _ _ _).1 (hb k)
      have hTq : IsUnit ((T k).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)}))) :=
        (hTu k).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})).mapMatrix
      have hRR : (R k * R' k).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) = 1 := by
        apply hTq.mul_left_cancel
        calc (T k).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) *
              (R k * R' k).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)}))
            = (T k * R k).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) *
              (R' k).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) := by
              simp only [Matrix.map_mul, Matrix.mul_assoc]
          _ = (zW (tw.Pi (k + 1)) * (F (k + 1)).T * R' k).map
              (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) := by rw [← h4, ← Matrix.map_mul]
          _ = (T k).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) * 1 := by rw [h6, Matrix.mul_one]
      calc (D k * R k * (R' k * C k)).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)}))
          = (D k).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) *
            (R k * R' k).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) *
            (C k).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) := by
            simp only [Matrix.map_mul, Matrix.mul_assoc]
        _ = (D k * C k).map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ (k + 1)})) := by
            rw [hRR, Matrix.mul_one, Matrix.map_mul]
        _ = _ := by rw [hDC k]
end GlobalTheory.BKLim.EtaleLimit
