-- Prove2me | solution 1 for GlobalTheory.HWL.conv_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:25:12.182886+00:00
-- url     : https://prove2.me/submissions/c317e3d1-e2ef-47ff-9a68-9f1ff7f47d55

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
import Theorems.hex_c9.hex_49.Thm_GlobalTheory_HWL_Disc_sc_of_le
import Theorems.hex_b8.hex_6d.Thm_GlobalTheory_HWL_Disc_SC_add
import Theorems.hex_60.hex_1a.Thm_GlobalTheory_HWL_Disc_SC_mul
import Theorems.hex_22.hex_5e.Thm_GlobalTheory_HWL_Disc_Ev_unique
import Theorems.hex_d9.hex_aa.Thm_GlobalTheory_HWL_Disc_Ev_add
import Theorems.hex_51.hex_46.Thm_GlobalTheory_HWL_Disc_exists_ev
import Theorems.hex_3f.hex_31.Thm_GlobalTheory_HWL_Disc_Ev_mul
import Theorems.hex_22.hex_84.Thm_GlobalTheory_HWL_Disc_sc_lg
import Theorems.hex_8b.hex_fe.Thm_GlobalTheory_HWL_Disc_ev_log
import Theorems.hex_65.hex_2b.Thm_GlobalTheory_HWL_completeSpace_finExt
import Theorems.hex_e6.hex_49.Thm_GlobalTheory_HWL_conv_iff_sc
import Theorems.hex_4d.hex_64.Thm_GlobalTheory_HWL_isExp_iff_ev
import Theorems.hex_46.hex_b2.Thm_GlobalTheory_HWL_norm_natCast_inv_le
import Theorems.hex_1e.hex_07.Thm_GlobalTheory_HWL_norm_integer_le_one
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
open GlobalTheory GlobalTheory.HWL
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries Filter Disc
variable {l : ℕ} [Fact l.Prime] {LL : FinExt l}
namespace GlobalTheory.HWL
theorem _root_.solution (l : ℕ) [Fact l.Prime] (LL : FinExt l) (ζ : ↥LL.1) (hζ : ‖((ζ : Om l)) - 1‖ < 1) :
    (∀ a : PowerSeries ↥LL.1, Conv a → ∃! e, IsExp ζ a e) ∧
    (∀ a b e f : PowerSeries ↥LL.1, Conv a → Conv b → IsExp ζ a e → IsExp ζ b f →
      Conv (a + b) ∧ Conv (a * b) ∧ IsExp ζ (a + b) (e + f) ∧ IsExp ζ (a * b) (e * f)) ∧
    (∀ a : PowerSeries ↥(OL LL), Conv (PowerSeries.map (algebraMap ↥(OL LL) ↥LL.1) a)) ∧
    Conv (logS LL) ∧ ((∃ j : ℕ, ζ ^ l ^ j = 1) → IsExp ζ (logS LL) PowerSeries.X) := by
  haveI := completeSpace_finExt LL
  have hy : ‖constantCoeff (C ζ * exp ↥LL.1 - 1)‖ < 1 := by
    have : constantCoeff (C ζ * exp ↥LL.1 - 1) = ζ - 1 := by simp
    rw [this]; exact hζ
  have hlog : Conv (logS LL) := (conv_iff_sc _).2 (sc_lg (norm_natCast_inv_le LL))
  refine ⟨fun a ha => ?_, fun a b e f ha hb he hf => ?_, fun a => ?_, hlog, fun ⟨j, hj⟩ => ?_⟩
  · obtain ⟨e, he⟩ := exists_ev hy ((conv_iff_sc a).1 ha)
    exact ⟨e, (isExp_iff_ev hζ ha e).2 he, fun f hf => ((isExp_iff_ev hζ ha f).1 hf).unique he⟩
  · have ha' := (conv_iff_sc a).1 ha
    have hb' := (conv_iff_sc b).1 hb
    have h1 := (conv_iff_sc _).2 (ha'.add hb')
    have h2 := (conv_iff_sc _).2 (ha'.mul hb')
    rw [isExp_iff_ev hζ ha] at he
    rw [isExp_iff_ev hζ hb] at hf
    exact ⟨h1, h2, (isExp_iff_ev hζ h1 _).2 (he.add hf), (isExp_iff_ev hζ h2 _).2 (Ev.mul hy ha' hb' he hf)⟩
  · refine (conv_iff_sc _).2 (sc_of_le 0 fun k => ?_)
    rw [coeff_map, pow_zero]
    exact norm_integer_le_one _
  · exact (isExp_iff_ev hζ hlog _).2
      (ev_log (norm_natCast_inv_le LL) hζ (pow_ne_zero j (Fact.out : l.Prime).ne_zero) hj)
end GlobalTheory.HWL
