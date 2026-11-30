-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.pint_hasFDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:14:47.782914+00:00
-- url     : https://prove2.me/submissions/574b159b-d510-401a-8bf4-7a11873ed3e3

import Definitions.hex_77.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothA
import Definitions.hex_10.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothB
import Theorems.hex_46.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_pd_hasFDerivAt
import Theorems.hex_29.hex_e8.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_pd_contDiff
import Theorems.hex_66.hex_2e.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_pd_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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


section
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
section linf
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
end linf
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section dx
end dx
section pint
variable {μ : Measure (Mt k r)} {h : Mt k r → ℝ} {Mh : ℝ} {U K : Set (Mt k r)}
private theorem intg_lemma (hμK : ∀ S : Set (Mt k r), IsCompact S → μ S < ∞) (hG : μ (GV k r)ᶜ = 0)
    (hh : AEStronglyMeasurable h μ) (hMh : ∀ᵐ y ∂μ, |h y| ≤ Mh) (hK : IsCompact K)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Θ : Mt k r → E} (hΘ : Continuous Θ)
    (hz : ∀ y : Mt k r, (Matrix.of y : Mat k r) ∈ GV k r → y ∉ K → Θ y = 0) :
    Integrable (fun y => h y • Θ y) μ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hΘ.continuousOn
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hint : Integrable (K.indicator fun _ => Mh * max C 0) μ :=
    (integrableOn_const (hμK K hK).ne enorm_ne_top).integrable_indicator hKm
  have hGae : ∀ᵐ y ∂μ, y ∈ (GV k r : Set (Mt k r)) := mem_ae_iff.2 hG
  refine hint.mono' (hh.smul hΘ.aestronglyMeasurable) ?_
  filter_upwards [hMh, hGae] with y hy1 hyG
  by_cases hyK : y ∈ K
  · rw [Set.indicator_of_mem hyK, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hy1 ((hC y hyK).trans (le_max_left _ _)) (norm_nonneg _) ((abs_nonneg _).trans hy1)
  · simp [Set.indicator, hyK, hz y hyG hyK]
end pint
section intg
variable {μ : Measure (Mt k r)} {h : Mt k r → ℝ} {Mh : ℝ} {K : Set (Mt k r)}
end intg
section expo
end expo
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
section rep
variable {X : SigData k r}
end rep
section vec
variable (D : RealPlaceData k r Wp Wq) (X : SigData k r)
variable {D X}
end vec
end ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {μ : Measure (Mt k r)} {h : Mt k r → ℝ} {Mh : ℝ} {U K : Set (Mt k r)}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
theorem _root_.solution (hμK : ∀ S : Set (Mt k r), IsCompact S → μ S < ∞) (hG : μ (GV k r)ᶜ = 0)
    (hh : AEStronglyMeasurable h μ) (hMh : ∀ᵐ y ∂μ, |h y| ≤ Mh) (hU : IsOpen U) (hK : IsCompact K)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ψ : Mt k r × Mt k r → E}
    (hΨ : ContDiff ℝ ninf Ψ)
    (hz : ∀ g ∈ U, ∀ y : Mt k r, (Matrix.of y : Mat k r) ∈ GV k r → y ∉ K → Ψ (g, y) = 0)
    {g₀ : Mt k r} (hg₀ : g₀ ∈ U) :
    HasFDerivAt (fun g => ∫ y, h y • Ψ (g, y) ∂μ) (∫ y, h y • pd Ψ (g₀, y) ∂μ) g₀ := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU g₀ hg₀
  have hcb : IsCompact (Metric.closedBall g₀ (ε / 2) ×ˢ K) := (isCompact_closedBall _ _).prod hK
  obtain ⟨C, hC⟩ := hcb.exists_bound_of_continuousOn (pd_contDiff hΨ).continuous.continuousOn
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hGae : ∀ᵐ y ∂μ, y ∈ (GV k r : Set (Mt k r)) := mem_ae_iff.2 hG
  have hΨc : ∀ g, Continuous fun y => Ψ (g, y) := fun g =>
    hΨ.continuous.comp (Continuous.prodMk continuous_const continuous_id)
  have hpc : ∀ g, Continuous fun y => pd Ψ (g, y) := fun g =>
    (pd_contDiff hΨ).continuous.comp (Continuous.prodMk continuous_const continuous_id)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun g y => h y • Ψ (g, y))
    (F' := fun g y => h y • pd Ψ (g, y)) (bound := K.indicator fun _ => Mh * max C 0)
    (Metric.ball_mem_nhds g₀ (half_pos hε)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun g => hh.smul (hΨc g).aestronglyMeasurable
  · exact intg_lemma hμK hG hh hMh hK (hΨc g₀) fun y hy hyK => hz g₀ hg₀ y hy hyK
  · exact hh.smul (hpc g₀).aestronglyMeasurable
  · filter_upwards [hMh, hGae] with y hy1 hyG g hg
    by_cases hyK : y ∈ K
    · rw [Set.indicator_of_mem hyK, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hy1 ((hC (g, y) ⟨Metric.ball_subset_closedBall hg, hyK⟩).trans (le_max_left _ _))
        (norm_nonneg _) ((abs_nonneg _).trans hy1)
    · have : pd Ψ (g, y) = 0 :=
        pd_zero hΨ hU hz g (hεU (Metric.ball_subset_ball (half_le_self hε.le) hg)) y hyG hyK
      simp [this, Set.indicator, hyK]
  · exact (integrableOn_const (hμK K hK).ne enorm_ne_top).integrable_indicator hKm
  · exact Filter.Eventually.of_forall fun y g _ => (pd_hasFDerivAt hΨ g y).const_smul (h y)
end ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
