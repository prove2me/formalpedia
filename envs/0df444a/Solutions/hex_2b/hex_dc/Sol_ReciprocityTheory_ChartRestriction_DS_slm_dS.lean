-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.slm_dS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:28:07.237682+00:00
-- url     : https://prove2.me/submissions/f49fa56a-e397-4d86-a5a0-a133063ef469

import Definitions.hex_5e.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_IsSmoothL2OfCasimirEigen
import Definitions.hex_18.hex_2b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ContDiffOnZeroOfContinuousOn
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_4e.hex_00.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SlmPhiCont
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_e9.hex_94.Thm_Formalism_REAL_exp_indefinite_unitary_holds
import Theorems.hex_a9.hex_f8.Thm_Formalism_REAL_hasDerivAt_mul_exp_smul_zero
import Theorems.hex_46.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_dS
import Theorems.hex_33.hex_de.Thm_ReciprocityTheory_ChartRestriction_DS_S7_Jm_mul_self
import Theorems.hex_9f.hex_69.Thm_ReciprocityTheory_ChartRestriction_DS_slmG_mat_apply
import Theorems.hex_f8.hex_d2.Thm_ReciprocityTheory_ChartRestriction_DS_slm_exists_ret
import Theorems.hex_46.hex_fd.Thm_ReciprocityTheory_ChartRestriction_DS_slm_mat_hD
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
open Finset Matrix MeasureTheory Set Filter Topology
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
local notation "JJ" => Formalism.REAL.Jm
variable {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {F : Matrix (Fin n) (Fin n) ℂ → ℂ} (hF : IsSmoothL2 ε F) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : Formalism.REAL.inG ε X) :
    dS (rreg ε) X (toL2 ε F) = ∑ c, ∑ d, X c d • toL2 ε (Formalism.REAL.Eab ε c d F) := by
  have h1U : Formalism.REAL.inUJ ε (1 : Matrix (Fin n) (Fin n) ℂ) := by
    unfold Formalism.REAL.inUJ
    simp
  obtain ⟨V, γ, hV, h1V, hγ, hγU, hγid⟩ := slm_exists_ret ε h1U
  have hD := slm_mat_hD hV hγ (slm_mc hγ) (slmPhi ε γ) (IsSmoothL2 ε) (Formalism.REAL.Eab ε)
    (fun G hG a b => hG.Eab a b) (fun G _ => slm_phi_cont hγ.continuousOn hγU G)
    (fun G hG q hq => slm_hint hV hγ hγU hG hq) F hF 1 h1V
  have hcurve : HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • X)) X 0 := by
    have h := Formalism.REAL.hasDerivAt_mul_exp_smul_zero (1 : Matrix (Fin n) (Fin n) ℂ) X
    simp only [Matrix.one_mul] at h
    exact h
  have h0 : NormedSpace.exp (((0:ℝ) : ℂ) • X) = 1 := by simp
  have hev1 : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), NormedSpace.exp ((t : ℂ) • X) ∈ V :=
    hcurve.continuousAt.preimage_mem_nhds (by rw [h0]; exact hV.mem_nhds h1V)
  have hexpU : ∀ t : ℝ, Formalism.REAL.inUJ ε (NormedSpace.exp ((t : ℂ) • X)) :=
    fun t => Formalism.REAL.exp_indefinite_unitary_holds n ε X hX t
  have hdγ : HasFDerivAt γ (fderiv ℝ γ 1) 1 :=
    ((hγ.differentiableOn (by simp)).differentiableAt (hV.mem_nhds h1V)).hasFDerivAt
  have hγc : HasDerivAt (fun t : ℝ => γ (NormedSpace.exp ((t : ℂ) • X))) (fderiv ℝ γ 1 X) 0 :=
    hdγ.comp_hasDerivAt_of_eq 0 hcurve h0.symm
  have hγc' : HasDerivAt (fun t : ℝ => γ (NormedSpace.exp ((t : ℂ) • X))) X 0 :=
    hcurve.congr_of_eventuallyEq (by filter_upwards [hev1] with t ht; exact hγid _ ht (hexpU t))
  have hfd : fderiv ℝ γ 1 X = X := hγc.unique hγc'
  have hγ1 : γ 1 = 1 := hγid 1 h1V h1U
  have hm1 : slmJi ε (γ 1) = 1 := by
    rw [hγ1]
    unfold slmJi
    simp [Formalism.REAL.Jm_mul_self]
  have hΦc := hD.comp_hasDerivAt_of_eq 0 hcurve h0.symm
  have hev2 : (fun t : ℝ => rreg ε (NormedSpace.exp ((t : ℂ) • X)) (toL2 ε F)) =ᶠ[𝓝 0]
      (slmPhi ε γ F ∘ fun t : ℝ => NormedSpace.exp ((t : ℂ) • X)) := by
    filter_upwards [hev1] with t ht
    simp only [Function.comp]
    rw [slm_phi_eq (hγU _ ht), hγid _ ht (hexpU t)]
  unfold dS
  refine ((hΦc.congr_of_eventuallyEq hev2).deriv).trans ?_
  refine (slmG_mat_apply γ (fun q => slmJi ε (γ q)) 1 (fun a b => slmPhi ε γ (Formalism.REAL.Eab ε a b F) 1) X).trans ?_
  simp only [hfd, hm1, Matrix.one_mul]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  unfold slmPhi
  rw [hγ1]
  simp only [Matrix.mul_one]
end ReciprocityTheory.ChartRestriction.DS
