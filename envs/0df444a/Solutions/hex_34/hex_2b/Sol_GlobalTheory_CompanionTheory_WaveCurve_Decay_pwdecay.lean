-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveCurve.Decay.pwdecay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:50:31.803602+00:00
-- url     : https://prove2.me/submissions/f6b8af4e-fe63-4a0e-bd5e-d67342a8c8a1

import Mathlib
import Definitions.hex_f0.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_CalcSteps
import Definitions.hex_4e.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusCurve
import Definitions.hex_ae.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PaleyWienerDecay
import Theorems.hex_5b.hex_92.Thm_GlobalTheory_CompanionTheory_WaveCurve_Decay_Tst_cont
import Theorems.hex_8b.hex_65.Thm_GlobalTheory_CompanionTheory_WaveCurve_Decay_Tst_cs
import Theorems.hex_6e.hex_d2.Thm_GlobalTheory_CompanionTheory_WaveCurve_Decay_tst_of_bump
import Theorems.hex_c2.hex_ff.Thm_GlobalTheory_CompanionTheory_WaveCurve_Decay_hg_continuous
import Theorems.hex_d3.hex_92.Thm_GlobalTheory_CompanionTheory_WaveCurve_Decay_hg_tendsto
import Theorems.hex_c5.hex_82.Thm_GlobalTheory_CompanionTheory_WaveCurve_Decay_ev_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1f.hex_c1.Thm_GlobalTheory_CompanionTheory_WaveCurve_coe_toC0
import Theorems.hex_2b.hex_b5.Thm_GlobalTheory_CompanionTheory_WaveCurve_fcurve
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
open MeasureTheory Filter Topology
open scoped ZeroAtInfty ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCurve GlobalTheory.CompanionTheory.WaveCurve.Decay
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc GlobalTheory.CompanionTheory.WaveCurve
local notation "sg(" y ")" => (((y : ℝ) : ℂ) ^ (1 / 2 : ℂ))
namespace GlobalTheory.CompanionTheory.WaveCurve.Decay
theorem _root_.solution : PWdecay := by
  intro c g T hb
  have hT := tst_of_bump hb
  refine ⟨fun m => ⟨hg_continuous hT c m, hg_tendsto hT c m⟩, fun N hN => ?_⟩
  set R : ℝ → ℂ := fun y => ((((1 + y ^ 2) ^ N)⁻¹ : ℝ) : ℂ) * hg c g y with hR
  have hW : Continuous fun y : ℝ => ((((1 + y ^ 2) ^ N)⁻¹ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Continuous.inv₀ (by fun_prop) fun y => by positivity)
  have hg0 := hg_continuous hT c 0
  have ht0 := hg_tendsto hT c 0
  simp only [pow_zero, one_mul] at hg0 ht0
  have hRc : Continuous R := hW.mul hg0
  have hRt : Tendsto R (cocompact ℝ) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun y => ‖hg c g y‖) (fun y => ?_) (by simpa using ht0.norm)
    rw [hR, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |((1 + y ^ 2) ^ N)⁻¹| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [sq_nonneg y]))
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  have hF : Continuous fun t => toC0 (wv c N 0 t) :=
    continuous_iff_continuousAt.2 fun t => (fcurve c N 0 (by omega) t).2.continuousAt
  have hH : Integrable fun t => (g t : ℂ) • toC0 (wv c N 0 t) :=
    (hT.cont.smul hF).integrable_of_hasCompactSupport hT.cs.smul_right
  ext y
  rw [coe_toC0 hRc hRt, ← ev_apply y, ← (ev y).integral_comp_comm hH]
  have e : ∀ t, ev y ((g t : ℂ) • toC0 (wv c N 0 t)) =
      ((cut c y * ((1 + y ^ 2) ^ N)⁻¹ : ℝ) : ℂ) * ((g t : ℂ) * chj 0 t y) := by
    intro t
    have h1 := (fcurve c N 0 (by omega) t).1
    rw [map_smul, ev_apply, coe_toC0 h1.1 h1.2, smul_eq_mul]
    unfold wv
    ring
  simp_rw [e]
  rw [integral_const_mul, hR]
  show _ = _ * ((cut c y : ℂ) * ct g y)
  unfold ct
  push_cast
  ring
end GlobalTheory.CompanionTheory.WaveCurve.Decay
