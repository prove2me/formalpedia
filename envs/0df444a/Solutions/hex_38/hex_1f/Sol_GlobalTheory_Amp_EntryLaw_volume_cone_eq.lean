-- Prove2me | solution 1 for GlobalTheory.Amp.EntryLaw.volume_cone_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:49:07.111807+00:00
-- url     : https://prove2.me/submissions/424eb726-e640-4207-834c-67c20f9bbac4

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_5c.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryMulVecEqOfFormEq
import Definitions.hex_52.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarUnitaryLastDiagonalEntryLaw
import Theorems.hex_d5.hex_25.Thm_P2M_GlobalTheory_Amp_EntryLaw_sq_nonneg__e54ac19afaf8
import Theorems.hex_62.hex_c7.Thm_GlobalTheory_Amp_EntryLaw_sq_cont
import Theorems.hex_81.hex_43.Thm_GlobalTheory_Amp_EntryLaw_volume_annulus
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.EntryLaw
namespace GlobalTheory.Amp.EntryLaw
theorem _root_.solution (k : ℕ) (t : ℝ) (h0 : 0 < t) (h1 : t ≤ 1) :
    volume (cone k t) = ∫⁻ y : Fin k → ℂ, ENNReal.ofReal (Real.pi * (1 - sq y / t)) := by
  have he : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℂ) (Fin.last k))
      volume (volume.prod volume) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => (volume : Measure ℂ)) (Fin.last k)
  have hSc : IsClosed {p : ℂ × (Fin k → ℂ) | (1 - t) * sq p.2 / t ≤ ‖p.1‖ ^ 2 ∧ ‖p.1‖ ^ 2 ≤ 1 - sq p.2} :=
    (isClosed_le ((continuous_const.mul (sq_cont.comp continuous_snd)).div_const t)
      (continuous_fst.norm.pow 2)).inter
      (isClosed_le (continuous_fst.norm.pow 2) (continuous_const.sub (sq_cont.comp continuous_snd)))
  have hpre : cone k t = MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℂ) (Fin.last k) ⁻¹'
      {p : ℂ × (Fin k → ℂ) | (1 - t) * sq p.2 / t ≤ ‖p.1‖ ^ 2 ∧ ‖p.1‖ ^ 2 ≤ 1 - sq p.2} := by
    ext x
    have hsplit : sq x = sq (Fin.removeNth (Fin.last k) x) + ‖x (Fin.last k)‖ ^ 2 := by
      unfold sq
      rw [Fin.sum_univ_castSucc]
      simp [Fin.removeNth, Fin.succAbove_last]
    simp only [cone, Set.mem_ofPred_eq, Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_symm_apply]
    rw [hsplit, div_le_iff₀ h0]
    have := sq_nonneg' (Fin.removeNth (Fin.last k) x)
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      constructor <;> nlinarith
  rw [hpre, he.measure_preimage hSc.measurableSet.nullMeasurableSet, Measure.prod_apply_symm hSc.measurableSet]
  refine lintegral_congr fun y => ?_
  have hy := sq_nonneg' y
  rw [show (fun z : ℂ => (z, y)) ⁻¹' {p : ℂ × (Fin k → ℂ) | (1 - t) * sq p.2 / t ≤ ‖p.1‖ ^ 2 ∧ ‖p.1‖ ^ 2 ≤ 1 - sq p.2}
      = {z : ℂ | (1 - t) * sq y / t ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ 1 - sq y} from rfl,
    volume_annulus _ _ (div_nonneg (mul_nonneg (sub_nonneg.2 h1) hy) h0.le)]
  congr 1
  field_simp
  ring
end GlobalTheory.Amp.EntryLaw
