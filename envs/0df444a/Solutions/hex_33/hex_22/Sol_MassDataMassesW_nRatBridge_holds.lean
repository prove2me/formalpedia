-- Prove2me | solution 1 for MassDataMassesW.nRatBridge_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:00:32.6425+00:00
-- url     : https://prove2.me/submissions/79d2063f-6af2-4fa0-8371-f08a3cfff4f1

import Definitions.hex_4f.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_NfinOfRatN
import Definitions.hex_b2.hex_94.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_NRatBridgeHolds
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_21.hex_9e.Thm_Formalism_L2_SG_AdBridge_ofHAFin_rat
import Theorems.hex_b6.hex_4e.Thm_Formalism_L2_SG_AdBridge_ofHAInf_rat
import Theorems.hex_5b.hex_69.Thm_Formalism_L2_SG_AdBridge_toHA_isBridge
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_53.hex_43.Thm_MassDataMassesW_NRatW_nfin_of_ratN
import Theorems.hex_a9.hex_09.Thm_MassDataMassesW_NRatW_ninf_of_ratN
import Theorems.hex_f8.hex_06.Thm_MassDataMassesW_NRatW_nsub_of_ratN
import Theorems.hex_cc.hex_37.Thm_MassDataMassesW_NRatW_ratN_of_AF
import Theorems.hex_a6.hex_52.Thm_MassDataMassesW_NRatW_ratN_of_fin
import Theorems.hex_d1.hex_31.Thm_MassDataMassesW_NRatW_sigR_inclR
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
open scoped TensorProduct
open Matrix NumberField
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets
open MassDataMassesW
open NRatW
namespace MassDataMassesW
theorem _root_.solution : NRatBridge := by
  intro D X hb u δ
  obtain ⟨hinfB, hfinB⟩ := toHA_isBridge X.B.I hb δ
  constructor
  · rintro ⟨hF, hN⟩
    obtain ⟨γ, hγ, hγe⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 hF)
    have hmat : HA.mat (AF X.B.I.F) X.B.I.cm.sig X.B.I.J (toHA X.B.I hb δ) =
        Formalism.UG.bc (inclR (AF X.B.I.F)) γ := hγe.symm
    have hM : ((HA.mat (AF X.B.I.F) X.B.I.cm.sig X.B.I.J (toHA X.B.I hb δ) :
        GL (Fin X.B.I.n) (AF X.B.I.F ⊗[X.B.I.F] X.B.I.E)) :
          Matrix (Fin X.B.I.n) (Fin X.B.I.n) (AF X.B.I.F ⊗[X.B.I.F] X.B.I.E)) =
        (γ : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (inclR (AF X.B.I.F)) := by
      rw [hmat]; rfl
    have hRat := ratN_of_AF X u _ _ hM hN
    have hinf : ∀ v, Formalism.MainNotions.S.uMat (δ.1 v) =
        (X.B.I.P v)⁻¹ * (γ : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ v) * X.B.I.P v :=
      fun v => (hinfB v).trans (ofHAInf_rat X.B.I _ γ hmat v)
    have hfin : X.B.I.fmat δ.2 =
        (γ : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F)) :=
      hfinB.trans (ofHAFin_rat X.B.I _ γ hmat)
    exact ⟨⟨γ, hγ, hinf, hfin⟩, ninf_of_ratN X u _ δ.1 hinf hRat, nfin_of_ratN X u _ δ.2 hfin hRat⟩
  · rintro ⟨⟨γ, hγ, hinf, hfin⟩, -, hNf⟩
    have hRat := ratN_of_fin X u _ δ.2 hfin hNf
    have hU : Formalism.UG.bc (inclR (F := X.B.I.F) (E := X.B.I.E) (AF X.B.I.F)) γ ∈
        HR (AF X.B.I.F) X.B.I.cm.sig X.B.I.J := by
      have hγ' : Formalism.UG.cT (starRingEnd X.B.I.E) (γ : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) * X.B.I.J *
          (γ : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) = X.B.I.J := hγ
      have e1 : Formalism.UG.cT (sigR (AF X.B.I.F) X.B.I.cm.sig)
          ((γ : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (inclR (AF X.B.I.F))) =
          (Formalism.UG.cT (starRingEnd X.B.I.E) (γ : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E)).map
            (inclR (AF X.B.I.F)) := by
        ext i j
        simp only [Formalism.UG.cT, Matrix.transpose_apply, Matrix.map_apply, sigR_inclR]
        rfl
      show Formalism.UG.cT (sigR (AF X.B.I.F) X.B.I.cm.sig)
          ((γ : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (inclR (AF X.B.I.F))) * JR (AF X.B.I.F) X.B.I.J *
          ((γ : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (inclR (AF X.B.I.F))) = JR (AF X.B.I.F) X.B.I.J
      rw [e1, JR, ← Matrix.map_mul, ← Matrix.map_mul, hγ']
    obtain ⟨h, hmat⟩ : ∃ h : HAd X.B.I, HA.mat (AF X.B.I.F) X.B.I.cm.sig X.B.I.J h =
        Formalism.UG.bc (inclR (AF X.B.I.F)) γ :=
      ⟨(⟨_, hU⟩ : HR (AF X.B.I.F) X.B.I.cm.sig X.B.I.J), rfl⟩
    have hq : (toHA X.B.I hb).symm h = δ := by
      obtain ⟨a1, a2⟩ := toHA_isBridge X.B.I hb ((toHA X.B.I hb).symm h)
      rw [ContinuousMulEquiv.apply_symm_apply] at a1 a2
      refine Prod.ext (funext fun v => ?_) ?_
      · exact Subtype.ext (Units.ext ((a1 v).trans ((ofHAInf_rat X.B.I h γ hmat v).trans (hinf v).symm)))
      · exact Subtype.ext (Units.ext (a2.trans ((ofHAFin_rat X.B.I h γ hmat).trans hfin.symm)))
    have hδ : toHA X.B.I hb δ = h := by
      rw [← hq]
      exact (toHA X.B.I hb).apply_symm_apply h
    rw [hδ]
    refine ⟨Subgroup.mem_subgroupOf.2 (Subgroup.mem_map.2 ⟨γ, hγ, hmat.symm⟩), ?_⟩
    have hM : ((HA.mat (AF X.B.I.F) X.B.I.cm.sig X.B.I.J h :
        GL (Fin X.B.I.n) (AF X.B.I.F ⊗[X.B.I.F] X.B.I.E)) :
          Matrix (Fin X.B.I.n) (Fin X.B.I.n) (AF X.B.I.F ⊗[X.B.I.F] X.B.I.E)) =
        (γ : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (inclR (AF X.B.I.F)) := by
      rw [hmat]; rfl
    exact nsub_of_ratN X u _ h hM hRat
end MassDataMassesW
