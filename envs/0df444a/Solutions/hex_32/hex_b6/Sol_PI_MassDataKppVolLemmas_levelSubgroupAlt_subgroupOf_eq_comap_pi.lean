-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.levelSubgroupAlt_subgroupOf_eq_comap_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:23:34.704043+00:00
-- url     : https://prove2.me/submissions/59882494-24df-4dad-9bce-62ef9ea05ee4

import Mathlib
import Definitions.hex_9b.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_MassDataKppVolOf
import Definitions.hex_08.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
import Definitions.hex_11.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocKMem
import Definitions.hex_6b.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CompPiVLocGSame
import Definitions.hex_a3.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CstNatCastApply
import Definitions.hex_fd.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Single
import Definitions.hex_2f.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_IdxProd
import Theorems.hex_86.hex_96.Thm_P2M_PI_MassDataKppVolLemmas_phiK_apply__e35979f9acf8
import Theorems.hex_32.hex_e7.Thm_PI_MassDataKppVolLemmas_IP_KppvS
import Theorems.hex_50.hex_38.Thm_P2M_PI_MassDataKppVolLemmas_g_ne_zero__28ea2cb466c5
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_d4.Thm_PI_MassDataKppVolLemmas_Bridge_tfHom_apply
import Theorems.hex_5d.hex_58.Thm_PI_MassDataKppVolLemmas_Comp_chi_idem
import Theorems.hex_89.hex_be.Thm_PI_MassDataKppVolLemmas_Comp_chi_int
import Theorems.hex_be.hex_be.Thm_PI_MassDataKppVolLemmas_Comp_chi_orth
import Theorems.hex_85.hex_c4.Thm_PI_MassDataKppVolLemmas_Comp_sep
import Theorems.hex_20.hex_3c.Thm_PI_MassDataKppVolLemmas_Cst_gc
import Theorems.hex_a9.hex_7e.Thm_PI_MassDataKppVolLemmas_Cst_int
import Theorems.hex_c5.hex_e7.Thm_PI_MassDataKppVolLemmas_LocB_K2set
import Theorems.hex_53.hex_9d.Thm_PI_MassDataKppVolLemmas_LocK_mem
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
open PI PI.MassDataKppVolLemmas
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets NumberField IsDedekindDomain
  Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open Formalism.MainNotions.S (AutInst)
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)
namespace PI.MassDataKppVolLemmas
theorem _root_.solution (hK : X.LevelSubgroupCharacter) (hL : X.LevelSubgroupNormalized) :
    (levelSubgroupOfCharacter X hK).subgroupOf (KsetSub X.B.I) =
      (Subgroup.pi Set.univ fun p => (KppvS X hb p).subgroupOf (KvS X p)).comap (phiK X hb) := by
  ext ⟨z, hz⟩
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_comap, Subgroup.mem_pi]
  simp only [Set.mem_univ, true_implies, Subgroup.mem_subgroupOf, phiK_apply₂, IP_KppvS X hb hK,
    Subgroup.mem_map, MonoidHom.coe_comp, Function.comp_apply, Bridge_tfHom_apply]
  constructor
  · intro h p
    exact ⟨z, h, rfl⟩
  · intro h
    have hgc := Cst_gc X.B.I (D.host.g 0) (D.host.g 1) (g_ne_zero₂ (D := D) 0) (g_ne_zero₂ (D := D) 1)
    rw [← X.g_eq] at hgc
    refine LocK_mem X.B.I X.K2 hK.1 hK.2.1 X.B.g (fun x hx => (hL.1 x hx).1) Finset.univ
      (fun p : TypX X => chi X.B.I p.1) (fun p => Comp_chi_idem X.B.I p.1)
      (fun p q hpq => Comp_chi_orth X.B.I p.1 q.1 fun h => hpq (Subtype.ext h))
      (cElt X.B.I (D.host.g 0) (D.host.g 1)) (Cst_int X.B.I _ _) hgc z hz ?_
    intro p _
    obtain ⟨w, hw, hwz⟩ := h p
    rw [Comp_sep X.B.I hb p.1 z w hwz.symm]
    exact LocB_K2set X.B.I _ _ _ _ _ (Comp_chi_idem X.B.I p.1) (Comp_chi_int X.B.I p.1) w hw
end PI.MassDataKppVolLemmas
