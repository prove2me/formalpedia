-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fwd.lintegral_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:05:23.296613+00:00
-- url     : https://prove2.me/submissions/97a1b4d6-0779-4bc3-9bcc-9614abc70dfc

import Definitions.hex_84.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ReproCoreStatement
import Definitions.hex_36.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_MeasurableIndicatorNormSq
import Theorems.hex_4c.hex_1b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Fwd_measurable_indicator_normSq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fwd
open Formalism.QuantumDeterminants
namespace ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fwd
theorem _root_.solution (k r : ℕ) (Vp : Type) [NormedAddCommGroup Vp] (μG : Measure (Mt k r))
    (W : Mat k r → Vp) (hG : Formalism.MainNotions.S.IsHaarOn (UH (Hpk k r)) μG)
    (hopen : ∀ U : Set (Mt k r), IsOpen U → (∃ y ∈ U, Matrix.of y ∈ UH (Hpk k r)) → 0 < μG U)
    (hW : ContinuousOn (fun y : Mt k r => W (Matrix.of y)) {y | Matrix.of y ∈ UH (Hpk k r)})
    (hne : ∃ y ∈ UH (Hpk k r), W y ≠ 0) :
    0 < ∫⁻ y, Set.indicator {y : Mt k r | Matrix.of y ∈ UH (Hpk k r)}
      (fun y => (‖W (Matrix.of y)‖₊ : ℝ≥0∞) ^ 2) y ∂μG := by
  obtain ⟨y0, hy0, hWy0⟩ := hne
  rw [lintegral_pos_iff_support (measurable_indicator_normSq k r Vp W hW)]
  have hy0' : (y0 : Mt k r) ∈ {y : Mt k r | Matrix.of y ∈ UH (Hpk k r)} := hy0
  have hnh : (fun y : Mt k r => W (Matrix.of y)) ⁻¹' {v | v ≠ 0} ∈
      nhdsWithin (y0 : Mt k r) {y : Mt k r | Matrix.of y ∈ UH (Hpk k r)} :=
    (hW _ hy0').preimage_mem_nhdsWithin (isOpen_ne.mem_nhds hWy0)
  obtain ⟨U, hUo, hyU, hUsub⟩ := mem_nhdsWithin.1 hnh
  have hpos : 0 < μG U := hopen U hUo ⟨y0, hyU, hy0⟩
  refine lt_of_lt_of_le hpos (measure_mono_ae ?_)
  have hae : ∀ᵐ y ∂μG, Matrix.of y ∈ UH (Hpk k r) := by
    rw [ae_iff]; simpa using hG.2.2.1
  filter_upwards [hae] with y hy hyU'
  have hyW : W (Matrix.of y) ≠ 0 := hUsub ⟨hyU', hy⟩
  show Set.indicator _ _ y ≠ 0
  rw [Set.indicator_of_mem (show y ∈ {y : Mt k r | Matrix.of y ∈ UH (Hpk k r)} from hy)]
  simpa using hyW
end ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fwd
