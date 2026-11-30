-- Prove2me | solution 1 for PositivityTheory.Xgn.SmallPotentialLimit.defect_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:49:26.844879+00:00
-- url     : https://prove2.me/submissions/8e4354e2-ee13-4d41-8d46-e20d86aacff9

import Mathlib
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_53.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityProperties
import Definitions.hex_03.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralCongrPotentials
import Definitions.hex_fe.hex_4b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInt
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_c2.hex_7c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_PointsIntegralSmallLimit
import Theorems.hex_a0.hex_53.Thm_PositivityTheory_Xgn_SmallPotentialLimit_defect_bound
import Theorems.hex_80.hex_76.Thm_PositivityTheory_Xgn_SmallPotentialLimit_defect_cont
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_88.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_PB_anSys_open_basics
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_3b.hex_86.Thm_ReciprocityTheory_AnForm_M_locDensCont
import Theorems.hex_c4.hex_9e.Thm_ReciprocityTheory_AnForm_M_logNormIntegrable
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_5c.hex_21.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_isClosed_bdry
import Theorems.hex_c4.hex_d7.Thm_ReciprocityTheory_AnForm_P_rW_ge
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial Filter Topology ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SmallPotentialLimit
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
variable {e : ℕ} {σ : Type} (S : AnSys e σ)
namespace PositivityTheory.Xgn.SmallPotentialLimit
theorem _root_.solution (a : σ) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ S.t₀) (Φ : Fin e → LocPot S.X)
    (hΦ : ∀ i, IsPotential S.A (Φ i)) : MIntegrable S.A Φ (fun y => S.ph a y - S.phT a t y) := by
  intro j Kc hK hKc
  have hcl : IsClosed (bdry S.s) := LeviFormBoundaryTopology.isClosed_bdry S.sec
  have hO : IsOpen ((S.A.chart j).target ∩ (S.A.chart j).symm ⁻¹' (bdry S.s)ᶜ) :=
    (S.A.chart j).isOpen_inter_preimage_symm hcl.isOpen_compl
  set O := (S.A.chart j).target ∩ (S.A.chart j).symm ⁻¹' (bdry S.s)ᶜ with hOdef
  have hnull := (anSys_open_basics e σ S).2.1 j
  have hae : (Kc : Set (Fin e → ℂ)) =ᵐ[volume] (Kc ∩ O : Set (Fin e → ℂ)) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with y hy
    refine propext ⟨fun h => ⟨h, hK h, ?_⟩, fun h => h.1⟩
    by_contra hcon
    exact hy ⟨hK h, hcon⟩
  refine IntegrableOn.congr_set_ae ?_ hae
  have hm : MeasurableSet (Kc ∩ O) := hKc.measurableSet.inter hO.measurableSet
  have i1 := (mIntegrableCont S.A Φ hΦ (fun _ => (1 : ℝ)) continuous_const j Kc hK hKc).mono_set
    (Set.inter_subset_left (t := O))
  have i2 := (logNormIntegrable S.A S.L S.s S.m S.W S.potL S.sec S.snc Φ hΦ j Kc hK hKc).mono_set
    (Set.inter_subset_left (t := O))
  have i3 := ((i1.norm.const_mul (Real.exp 1)).add (i2.norm.const_mul 2)).const_mul (|S.C| + |S.C₅|)
  refine Integrable.mono' i3 ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ hm
    refine ContinuousOn.mul ?_ ((locDensCont S.A Φ hΦ j).mono fun y hy => hy.2.1)
    exact (defect_cont S a h0 h1).comp ((S.A.chart j).continuousOn_symm.mono fun y hy => hy.2.1)
      fun y hy => hy.2.2
  · filter_upwards [ae_restrict_mem hm] with y hy
    have hb := defect_bound S a h0 h1 (y := (S.A.chart j).symm y) hy.2.2
    have hr : Real.exp 1 ≤ rW S.L S.s ((S.A.chart j).symm y) := rW_ge S.L S.s S.norm_le _
    have hl : Real.log (rW S.L S.s ((S.A.chart j).symm y)) ≤
        Real.exp 1 + 2 * |logNormSec S.L S.s ((S.A.chart j).symm y)| := by
      have := Real.log_le_sub_one_of_pos (lt_of_lt_of_le (Real.exp_pos 1) hr)
      have h2 := neg_abs_le (logNormSec S.L S.s ((S.A.chart j).symm y))
      unfold rW at this ⊢
      linarith
    have hc : 0 ≤ |S.C| + |S.C₅| := by positivity
    have hb2 := hb.trans (mul_le_mul_of_nonneg_left hl hc)
    have := mul_le_mul_of_nonneg_right hb2 (abs_nonneg (locDens S.A Φ j y))
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, one_mul]
    linarith
end PositivityTheory.Xgn.SmallPotentialLimit
