-- Prove2me | solution 1 for PI.IwaMeasEx.MFI.addHaar_map_mulU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:12:56.802949+00:00
-- url     : https://prove2.me/submissions/55ee6a49-5a77-492a-9117-0ce2bcc2f833

import Definitions.hex_12.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_MeasureEqRelIndexMul
import Definitions.hex_60.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_RelIndexUH
import Definitions.hex_8e.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_LeviSizesMeasurable
import Definitions.hex_bc.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_LocallyCompactAEf
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_8c.hex_4b.Thm_PI_IwaMeasEx_MFI_mem_uH_iff
import Theorems.hex_b9.hex_92.Thm_PI_IwaMeasEx_MFI_relIndex_uH
import Theorems.hex_55.hex_44.Thm_PI_IwaMeasEx_MF_haar_map_eq_relIndex
import Theorems.hex_b7.hex_53.Thm_PI_IwaMeasEx_MF_measure_eq_relIndex_mul
import Theorems.hex_34.hex_4c.Thm_PI_IwaMeasEx_Nrm_isCompact_IntAf
import Theorems.hex_4b.hex_fb.Thm_PI_IwaMeasEx_Nrm_isOpen_IntAf
import Theorems.hex_71.hex_f4.Thm_PI_IwaMeasEx_Nrm_nrmF_pos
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
open PI PI.IwaMeasEx PI.IwaMeasEx.MFI
open MeasureTheory Measure NumberField
open scoped ENNReal NNReal TensorProduct
open Formalism.MainNotions.S Formalism.L2.S.S7.GLOne PI.IwaMeasEx.Nrm
variable (I : AutInst)
attribute [local instance] AfT.tAf Nrm.topRing Nrm.t2 Nrm.mAf Nrm.borel_mAf
attribute [local instance] locallyCompact_AEf
namespace PI.IwaMeasEx.MFI
theorem _root_.solution (u : (AEf I)ˣ) (hu : (u : AEf I) ∈ IntAf I.F I.E) :
    (addHaar : Measure (AEf I)).map (mulU I u) = ENNReal.ofReal (nrmF I u)⁻¹ • addHaar := by
  set φ := mulU I u
  set O := oH I
  set V : AddSubgroup (AEf I) := O.comap φ.toAddEquiv.toAddMonoidHom with hV
  have hOV : O ≤ V := fun x hx => (IntAf I.F I.E).mul_mem hu hx
  have hOo : IsOpen (O : Set (AEf I)) := isOpen_IntAf I
  have hOc : IsCompact (O : Set (AEf I)) := isCompact_IntAf I
  have hcomap : (uH I (u : AEf I)).comap φ.toAddEquiv.toAddMonoidHom = O := by
    ext x
    show (u : AEf I) * x ∈ uH I (u : AEf I) ↔ x ∈ IntAf I.F I.E
    rw [mem_uH_iff, ← mul_assoc, Units.inv_mul, one_mul]
  have hmap : V.map φ.toAddEquiv.toAddMonoidHom = O :=
    AddSubgroup.map_comap_eq_self_of_surjective φ.surjective O
  have hidx : O.relIndex V = (uH I (u : AEf I)).relIndex O := by
    calc O.relIndex V = ((uH I (u : AEf I)).comap φ.toAddEquiv.toAddMonoidHom).relIndex V := by rw [hcomap]
      _ = (uH I (u : AEf I)).relIndex (V.map φ.toAddEquiv.toAddMonoidHom) :=
        AddSubgroup.relIndex_comap _ φ.toAddEquiv.toAddMonoidHom V
      _ = (uH I (u : AEf I)).relIndex O := by rw [hmap]
  have hR := relIndex_uH I u hu
  have hpos : 0 < nrmF I u := nrmF_pos I u
  have hW : O ⊓ V = O := inf_eq_left.2 hOV
  have hne : O.relIndex V ≠ 0 := by
    intro h0
    rw [hidx] at h0
    rw [h0, Nat.cast_zero] at hR
    exact (inv_ne_zero hpos.ne') hR.symm
  have h1 : (O ⊓ V).relIndex O ≠ 0 := by rw [hW, AddSubgroup.relIndex_self]; exact one_ne_zero
  have h2 : (O ⊓ V).relIndex V ≠ 0 := by rw [hW]; exact hne
  have hs := PI.IwaMeasEx.MF.addHaar_map_eq_addRelIndex φ O hOo hOc h1 h2
  rw [hs, hW, AddSubgroup.relIndex_self, hidx, hR]
  simp
end PI.IwaMeasEx.MFI
