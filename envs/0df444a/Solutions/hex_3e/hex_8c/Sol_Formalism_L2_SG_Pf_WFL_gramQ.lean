-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WFL.gramQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:14:56.901979+00:00
-- url     : https://prove2.me/submissions/4e89802b-58e8-483a-a19a-22a57034c442

import Mathlib
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Theorems.hex_45.hex_d5.Thm_Formalism_L2_SG_Pf_WFL_idx_cases
import Theorems.hex_13.hex_5a.Thm_Formalism_L2_SG_Pf_WFL_colQ_eI
import Theorems.hex_bb.hex_e4.Thm_Formalism_L2_SG_Pf_WFL_colQ_wI
import Theorems.hex_79.hex_e0.Thm_Formalism_L2_SG_Pf_WFL_colQ_wI_last
import Theorems.hex_45.hex_22.Thm_Formalism_L2_SG_Pf_WFL_colQ_esI
import Theorems.hex_37.hex_d4.Thm_Formalism_L2_SG_Pf_WFL_hJ_swap
import Theorems.hex_7b.hex_0d.Thm_Formalism_L2_SG_Pf_WFL_gram_apply
import Theorems.hex_ca.hex_22.Thm_Formalism_L2_SG_Pf_WFL_Hpk_ee
import Theorems.hex_04.hex_12.Thm_Formalism_L2_SG_Pf_WFL_Hpk_ew
import Theorems.hex_28.hex_c8.Thm_Formalism_L2_SG_Pf_WFL_Hpk_ef
import Theorems.hex_c1.hex_1c.Thm_Formalism_L2_SG_Pf_WFL_Hpk_we
import Theorems.hex_58.hex_e7.Thm_Formalism_L2_SG_Pf_WFL_Hpk_ww
import Theorems.hex_7e.hex_f0.Thm_Formalism_L2_SG_Pf_WFL_Hpk_wf
import Theorems.hex_14.hex_72.Thm_Formalism_L2_SG_Pf_WFL_Hpk_fe
import Theorems.hex_f4.hex_49.Thm_Formalism_L2_SG_Pf_WFL_Hpk_fw
import Theorems.hex_1a.hex_a0.Thm_Formalism_L2_SG_Pf_WFL_Hpk_ff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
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
open Matrix MeasureTheory Formalism.L2.SG.HidaSetting Formalism.QuantumDeterminants
open scoped InnerProductSpace
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.WFL
theorem _root_.solution {ε : Fin (2 * r + k + 1) → Bool} {e f : Fin r → Fin (2 * r + k + 1) → ℂ}
    {wf : Fin k → Fin (2 * r + k + 1) → ℂ} {z0 : Fin (2 * r + k + 1) → ℂ} (hF : IsFrameJ ε e f wf z0) :
    (Qm e f wf z0)ᴴ * Formalism.REAL.Jm ε * Qm e f wf z0 = Hpk k r := by
  ext i j
  rw [gram_apply]
  have hc : ∀ j, (fun t => Qm e f wf z0 t j) = colQ e f wf z0 j := fun j => by ext t; rfl
  rw [hc, hc]
  rcases idx_cases (k := k) (r := r) i with ⟨a, rfl⟩ | ⟨c, rfl⟩ | ⟨a, rfl⟩ <;>
  rcases idx_cases (k := k) (r := r) j with ⟨b, rfl⟩ | ⟨d, rfl⟩ | ⟨b, rfl⟩
  · rw [colQ_eI, colQ_eI, hF.ee, Hpk_ee]
  · by_cases hdk : d.val < k
    · rw [colQ_eI, colQ_wI _ _ _ _ _ hdk, hF.ew, Hpk_ew]
    · rw [colQ_eI, colQ_wI_last _ _ _ _ _ (by have := d.isLt; omega), hF.ez, Hpk_ew]
  · rw [colQ_eI, colQ_esI, hF.ef, Hpk_ef]
  · by_cases hck : c.val < k
    · rw [colQ_wI _ _ _ _ _ hck, colQ_eI, hJ_swap, hF.ew, star_zero, Hpk_we]
    · rw [colQ_wI_last _ _ _ _ _ (by have := c.isLt; omega), colQ_eI, hJ_swap, hF.ez, star_zero, Hpk_we]
  · rw [Hpk_ww]
    by_cases hck : c.val < k <;> by_cases hdk : d.val < k
    · rw [colQ_wI _ _ _ _ _ hck, colQ_wI _ _ _ _ _ hdk, hF.ww]
      by_cases hcd : c = d
      · subst hcd; rw [if_pos rfl, if_pos rfl, if_neg (by omega)]
      · have hv : c.val ≠ d.val := fun h => hcd (Fin.ext h)
        have h1 : ¬ (⟨c.val, hck⟩ : Fin k) = ⟨d.val, hdk⟩ := fun h => hv (Fin.mk.inj h)
        rw [if_neg h1, if_neg hcd]
    · rw [colQ_wI _ _ _ _ _ hck, colQ_wI_last _ _ _ _ _ (by have := d.isLt; omega), hJ_swap, hF.zw, star_zero,
        if_neg (fun h => by subst h; omega)]
    · rw [colQ_wI_last _ _ _ _ _ (by have := c.isLt; omega), colQ_wI _ _ _ _ _ hdk, hF.zw,
        if_neg (fun h => by subst h; omega)]
    · have e1 : c = d := Fin.ext (by have := c.isLt; have := d.isLt; omega)
      subst e1
      rw [colQ_wI_last _ _ _ _ _ (by have := c.isLt; omega), hF.zz, if_pos rfl, if_pos (by have := c.isLt; omega)]
  · by_cases hck : c.val < k
    · rw [colQ_wI _ _ _ _ _ hck, colQ_esI, hJ_swap, hF.fw, star_zero, Hpk_wf]
    · rw [colQ_wI_last _ _ _ _ _ (by have := c.isLt; omega), colQ_esI, hJ_swap, hF.fz, star_zero, Hpk_wf]
  · rw [colQ_esI, colQ_eI, hJ_swap, hF.ef, Hpk_fe]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg (Ne.symm hab), if_neg hab, star_zero]
  · by_cases hdk : d.val < k
    · rw [colQ_esI, colQ_wI _ _ _ _ _ hdk, hF.fw, Hpk_fw]
    · rw [colQ_esI, colQ_wI_last _ _ _ _ _ (by have := d.isLt; omega), hF.fz, Hpk_fw]
  · rw [colQ_esI, colQ_esI, hF.ff, Hpk_ff]
end Formalism.L2.SG.Pf.WFL
