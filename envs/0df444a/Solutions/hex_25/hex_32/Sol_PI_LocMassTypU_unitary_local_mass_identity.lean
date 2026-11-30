-- Prove2me | solution 1 for PI.LocMassTypU.unitary_local_mass_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:41:20.823898+00:00
-- url     : https://prove2.me/submissions/2969fc76-2cf7-4acd-91e3-cc21792490d4

import Definitions.hex_47.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_Development
import Definitions.hex_7a.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_SelfDualMeasureSFinite
import Definitions.hex_34.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_UnitaryLocalMassIdentity
import Theorems.hex_63.hex_f3.Thm_PI_LocMassTypU_uo_eq
import Theorems.hex_79.hex_07.Thm_PI_LocMassTypU_uog_eq
import Theorems.hex_a6.hex_01.Thm_PI_LocMassTypU_boxS_add
import Theorems.hex_1a.hex_9f.Thm_PI_LocMassTypU_boxS_neg
import Theorems.hex_b3.hex_39.Thm_PI_LocMassTypU_uog_subset
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_95.hex_82.Thm_LocMassOrdSF_finDim_FE
import Theorems.hex_9a.hex_7d.Thm_LocMassOrdSF_sc_tens
import Theorems.hex_78.hex_f4.Thm_LocMassOrdSF_secondCountable_Fv
import Theorems.hex_30.hex_f2.Thm_LocMassOrdSF_self_dual_measure_sFinite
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
open PI PI.LocMassTypU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol MeasureTheory NumberField IsDedekindDomain
  Topology
open scoped TensorProduct
open PI.LocMassTypW
namespace PI.LocMassTypU
theorem _root_.solution : StepU := by
  intro F E _ _ _ _ _ σ n J ψ v r g hStd hg _
  have := LocMassOrdSF.finDim_FE (F := F) (E := E)
  have := LocMassOrdSF.secondCountable_Fv v
  have := LocMassOrdSF.sc_tens (F := F) (E := E) (Fv F v)
  have := LocMassOrdSF.isTopRing_tens (F := F) (E := E) (Fv F v)
  have : BorelSpace (Fv F v ⊗[F] E) := ⟨rfl⟩
  have hSF : SFinite (sdE (E := E) ψ v (UIdx r)) := LocMassOrdSF.self_dual_measure_sFinite σ J ψ v hStd r
  have hInv : (sdE (E := E) ψ v (UIdx r)).IsAddLeftInvariant := by
    unfold sdE
    split_ifs with h
    · have := h.choose_spec.1
      infer_instance
    · exact ⟨fun _ => Measure.map_zero _⟩
  set μ := sdE (E := E) ψ v (UIdx r) with hμ
  have hmp : MeasurePreserving (MeasurableEquiv.shearAddRight (UIdx r → Fv F v ⊗[F] E))
      (μ.prod μ) (μ.prod μ) := measurePreserving_prod_add μ μ
  have hpre : (MeasurableEquiv.shearAddRight (UIdx r → Fv F v ⊗[F] E)) ⁻¹' deepCongruenceVolume v g r =
      UO v r ×ˢ UOg (E := E) v g r := by
    ext ⟨x, y⟩
    show (x, x + y) ∈ deepCongruenceVolume v g r ↔ x ∈ UO v r ∧ y ∈ UOg (E := E) v g r
    constructor
    · rintro ⟨hx, -, hd⟩
      refine ⟨hx, ?_⟩
      have hd' : x - (x + y) ∈ boxS (E := E) v (cG v g r) := hd
      have := boxS_neg hd'
      rw [uog_eq]
      simpa using this
    · rintro ⟨hx, hy⟩
      have hy' : y ∈ UO v r := uog_subset hg r hy
      rw [uo_eq] at hx hy'
      rw [uog_eq] at hy
      refine ⟨hx, boxS_add hx hy', ?_⟩
      have h1 := boxS_neg hy
      have e : x - (x + y) = -y := by abel
      show x - (x + y) ∈ boxS (E := E) v (cG v g r)
      rw [e]
      exact h1
  unfold volU
  rw [← hmp.measure_preimage_equiv, hpre, Measure.prod_prod, ENNReal.toReal_mul]
end PI.LocMassTypU
