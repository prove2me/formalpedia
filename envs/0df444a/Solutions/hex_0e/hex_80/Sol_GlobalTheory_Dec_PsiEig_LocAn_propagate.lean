-- Prove2me | solution 1 for GlobalTheory.Dec.PsiEig.LocAn.propagate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:23:57.052129+00:00
-- url     : https://prove2.me/submissions/9f38be59-0061-48d2-a217-7659efda1811

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_bd.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiCentreEigenfunctionDiscreteSeriesStatement
import Definitions.hex_38.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiRestrictionHolomorphicNearOneStatement
import Definitions.hex_55.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesRealAnalyticStatement
import Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesCentreEigenfunctionsDiscreteSeries
import Theorems.hex_50.hex_6b.Thm_GlobalTheory_Dec_PsiEig_hasDerivAt_curveR
import Theorems.hex_21.hex_38.Thm_GlobalTheory_Dec_PsiEig_analyticAt_curveR
import Theorems.hex_02.hex_56.Thm_GlobalTheory_Dec_PsiEig_analyticAt_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_e9.hex_94.Thm_Formalism_REAL_exp_indefinite_unitary_holds
import Theorems.hex_d9.hex_6c.Thm_Formalism_REAL_indefinite_unitary_closed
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
open MeasureTheory Matrix Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.PsiEig
variable {n : ℕ}
local notation "Mt" => Matrix (Fin n) (Fin n) ℂ
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.Dec.PsiEig
namespace LocAn
theorem _root_.solution {ε : Fin n → Bool} {f : Mt → ℂ} (h : LocAn ε f) {g X : Mt} (hX : inG ε X)
    (h0 : ∀ᶠ z in 𝓝 g, inUJ ε z → f z = 0) :
    ∀ᶠ z in 𝓝 (g * NormedSpace.exp X), inUJ ε z → f z = 0 := by
  by_cases hg : inUJ ε g
  · obtain ⟨V, hV, hVo, hgV⟩ := mem_nhds_iff.1 h0
    have hexp : ∀ t : ℝ, inUJ ε (NormedSpace.exp ((t : ℂ) • X)) := Formalism.REAL.exp_indefinite_unitary_holds n ε X hX
    have hmul : ∀ a b : Mt, inUJ ε a → inUJ ε b → inUJ ε (a * b) := by
      intro a b ha hb
      have ha' : aᴴ * Formalism.REAL.Jm ε * a = Formalism.REAL.Jm ε := ha
      have hb' : bᴴ * Formalism.REAL.Jm ε * b = Formalism.REAL.Jm ε := hb
      show (a * b)ᴴ * Formalism.REAL.Jm ε * (a * b) = Formalism.REAL.Jm ε
      rw [Matrix.conjTranspose_mul]
      calc bᴴ * aᴴ * Formalism.REAL.Jm ε * (a * b) = bᴴ * (aᴴ * Formalism.REAL.Jm ε * a) * b := by
            simp only [Matrix.mul_assoc]
        _ = Formalism.REAL.Jm ε := by rw [ha', hb']
    have hcurve : ∀ w : Mt, Continuous (fun t : ℝ => g * NormedSpace.exp ((t : ℂ) • X) * w) := fun w =>
      (continuous_iff_continuousAt.2 fun t => (hasDerivAt_curveR g X t).continuousAt).matrix_mul continuous_const
    have core : ∀ w, inUJ ε w → g * w ∈ V → f (g * NormedSpace.exp X * w) = 0 := by
      intro w hw hgw
      have hp : ∀ t : ℝ, inUJ ε (g * NormedSpace.exp ((t : ℂ) • X) * w) := fun t =>
        hmul _ _ (hmul _ _ hg (hexp t)) hw
      have han : AnalyticOnNhd ℝ (fun t : ℝ => f (g * NormedSpace.exp ((t : ℂ) • X) * w)) Set.univ := by
        intro t _
        obtain ⟨F, hF, hev⟩ := h _ (hp t)
        have hpa : AnalyticAt ℝ (fun s : ℝ => g * NormedSpace.exp ((s : ℂ) • X) * w) t :=
          analyticAt_mul (analyticAt_curveR g X t) analyticAt_const
        have hcomp : AnalyticAt ℝ (fun s : ℝ => F (g * NormedSpace.exp ((s : ℂ) • X) * w)) t :=
          AnalyticAt.comp (f := fun s : ℝ => g * NormedSpace.exp ((s : ℂ) • X) * w) hF hpa
        refine hcomp.congr ?_
        have := (hcurve w).continuousAt.eventually hev
        filter_upwards [this] with s hs
        exact (hs (hp s)).symm
      have hz : (fun t : ℝ => f (g * NormedSpace.exp ((t : ℂ) • X) * w)) =ᶠ[𝓝 0] 0 := by
        have hVn : V ∈ 𝓝 ((fun t : ℝ => g * NormedSpace.exp ((t : ℂ) • X) * w) 0) := by
          simpa using hVo.mem_nhds hgw
        have hV0 : ∀ᶠ s : ℝ in 𝓝 0, g * NormedSpace.exp ((s : ℂ) • X) * w ∈ V :=
          (hcurve w).continuousAt.preimage_mem_nhds hVn
        filter_upwards [hV0] with s hs
        exact hV hs (hp s)
      have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 0) hz
        (Set.mem_univ 1)
      simpa using this
    set a := g * NormedSpace.exp X with ha_def
    have ha : inUJ ε a := hmul _ _ hg (by simpa using hexp 1)
    have ha' : aᴴ * Formalism.REAL.Jm ε * a = Formalism.REAL.Jm ε := ha
    have hJJ : ∀ M : Mt, Formalism.REAL.Jm ε * (Formalism.REAL.Jm ε * M) = M := fun M => by
      rw [← Matrix.mul_assoc, Formalism.REAL.Jm_mul_self, Matrix.one_mul]
    set B := Formalism.REAL.Jm ε * aᴴ * Formalism.REAL.Jm ε with hB_def
    have hleft : B * a = 1 := by
      rw [hB_def]
      calc Formalism.REAL.Jm ε * aᴴ * Formalism.REAL.Jm ε * a = Formalism.REAL.Jm ε * (aᴴ * Formalism.REAL.Jm ε * a) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [ha', Formalism.REAL.Jm_mul_self]
    have hright : a * B = 1 := mul_eq_one_comm.1 hleft
    have hBJB : Bᴴ * Formalism.REAL.Jm ε * B = Formalism.REAL.Jm ε := by
      have e1 : Bᴴ = Formalism.REAL.Jm ε * a * Formalism.REAL.Jm ε := by
        rw [hB_def]; simp only [Matrix.conjTranspose_mul, Formalism.REAL.Jm_conjTranspose,
          Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [e1]
      have hr' : a * (Formalism.REAL.Jm ε * (aᴴ * Formalism.REAL.Jm ε)) = 1 := by
        rw [← hright, hB_def]; simp only [Matrix.mul_assoc]
      calc Formalism.REAL.Jm ε * a * Formalism.REAL.Jm ε * Formalism.REAL.Jm ε * B
          = Formalism.REAL.Jm ε * (a * (Formalism.REAL.Jm ε * (aᴴ * Formalism.REAL.Jm ε))) := by
            rw [hB_def]; simp only [Matrix.mul_assoc, hJJ]
        _ = Formalism.REAL.Jm ε := by rw [hr', Matrix.mul_one]
    have hc : Continuous (fun q : Mt => g * (B * q)) := continuous_const.matrix_mul (continuous_const.matrix_mul continuous_id)
    have hnb : ∀ᶠ q in 𝓝 a, g * (B * q) ∈ V :=
      hc.continuousAt.preimage_mem_nhds (by rw [hleft, Matrix.mul_one]; exact hVo.mem_nhds hgV)
    filter_upwards [hnb] with q hq hqJ
    have hqJ' : qᴴ * Formalism.REAL.Jm ε * q = Formalism.REAL.Jm ε := hqJ
    have hw : inUJ ε (B * q) := by
      show (B * q)ᴴ * Formalism.REAL.Jm ε * (B * q) = Formalism.REAL.Jm ε
      rw [Matrix.conjTranspose_mul]
      calc qᴴ * Bᴴ * Formalism.REAL.Jm ε * (B * q) = qᴴ * (Bᴴ * Formalism.REAL.Jm ε * B) * q := by
            simp only [Matrix.mul_assoc]
        _ = Formalism.REAL.Jm ε := by rw [hBJB, hqJ']
    have := core _ hw hq
    rwa [← Matrix.mul_assoc, hright, Matrix.one_mul] at this
  · have hcl : IsClosed {z : Mt | inUJ ε z} := Formalism.REAL.indefinite_unitary_closed n ε
    have hne : ¬ inUJ ε (g * NormedSpace.exp X) := by
      intro hgx
      apply hg
      have hexp : inUJ ε (NormedSpace.exp (((-1 : ℝ) : ℂ) • X)) := Formalism.REAL.exp_indefinite_unitary_holds n ε X hX (-1)
      have e : g = g * NormedSpace.exp X * NormedSpace.exp (((-1 : ℝ) : ℂ) • X) := by
        rw [Matrix.mul_assoc, ← Matrix.exp_add_of_commute X _ ((Commute.refl X).smul_right _)]
        simp
      rw [e]
      have ha' : (g * NormedSpace.exp X)ᴴ * Formalism.REAL.Jm ε * (g * NormedSpace.exp X) = Formalism.REAL.Jm ε := hgx
      have hb' : (NormedSpace.exp (((-1 : ℝ) : ℂ) • X))ᴴ * Formalism.REAL.Jm ε * NormedSpace.exp (((-1 : ℝ) : ℂ) • X)
          = Formalism.REAL.Jm ε := hexp
      show (g * NormedSpace.exp X * NormedSpace.exp (((-1 : ℝ) : ℂ) • X))ᴴ * Formalism.REAL.Jm ε *
        (g * NormedSpace.exp X * NormedSpace.exp (((-1 : ℝ) : ℂ) • X)) = Formalism.REAL.Jm ε
      rw [Matrix.conjTranspose_mul]
      calc (NormedSpace.exp (((-1 : ℝ) : ℂ) • X))ᴴ * (g * NormedSpace.exp X)ᴴ * Formalism.REAL.Jm ε *
            (g * NormedSpace.exp X * NormedSpace.exp (((-1 : ℝ) : ℂ) • X))
          = (NormedSpace.exp (((-1 : ℝ) : ℂ) • X))ᴴ * ((g * NormedSpace.exp X)ᴴ * Formalism.REAL.Jm ε *
            (g * NormedSpace.exp X)) * NormedSpace.exp (((-1 : ℝ) : ℂ) • X) := by simp only [Matrix.mul_assoc]
        _ = Formalism.REAL.Jm ε := by rw [ha', hb']
    filter_upwards [hcl.isOpen_compl.mem_nhds hne] with z hz hzJ
    exact absurd hzJ hz
end LocAn
end GlobalTheory.Dec.PsiEig
