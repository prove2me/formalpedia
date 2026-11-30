-- Prove2me | solution 1 for PositivityTheory.Xgp.an_two.locUnif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:39:47.731157+00:00
-- url     : https://prove2.me/submissions/a63e5364-8d66-4ba0-9ecb-4bcdbca75aed

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_fa.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SingularWeightMonotoneRegularization
import Definitions.hex_53.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityProperties
import Definitions.hex_1b.hex_8a.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XAnTwo
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.an_two
namespace PositivityTheory.Xgp.an_two
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (s : X → X → ℂ)
    (hO : IsOpen (bdry s)ᶜ) (ph : X → ℝ) (phT : ℝ → X → ℝ) (h : IsRegFamilyC2 A s ph phT) :
    TendstoLocallyUniformlyOn phT ph (𝓝[>] 0) (bdry s)ᶜ := by
  intro u hu x hx
  obtain ⟨j, hj⟩ := A.cover x
  set c := A.chart j with hc
  have hO' : IsOpen (c.target ∩ c.symm ⁻¹' (bdry s)ᶜ) := c.isOpen_inter_preimage_symm hO
  have hz : c x ∈ c.target ∩ c.symm ⁻¹' (bdry s)ᶜ := by
    refine ⟨c.map_source hj, ?_⟩
    show c.symm (c x) ∈ (bdry s)ᶜ
    rw [c.left_inv hj]
    exact hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO' (c x) hz
  have hsub : Metric.closedBall (c x) (r / 2) ⊆ c.target ∩ c.symm ⁻¹' (bdry s)ᶜ :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hunif := (h j (Metric.closedBall (c x) (r / 2)) hsub (isCompact_closedBall _ _)).1
  refine ⟨c.source ∩ c ⁻¹' Metric.ball (c x) (r / 2), ?_, ?_⟩
  · apply nhdsWithin_le_nhds
    exact Filter.inter_mem (c.open_source.mem_nhds hj)
      ((c.continuousAt hj).preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hr)))
  · filter_upwards [hunif u hu] with t ht y hy
    have e : c.symm (c y) = y := c.left_inv hy.1
    have := ht (c y) (Metric.ball_subset_closedBall hy.2)
    simp only [Function.comp] at this
    rw [← hc, e] at this
    exact this
end PositivityTheory.Xgp.an_two
