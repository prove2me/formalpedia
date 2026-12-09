-- Prove2me | solution 1 for Noba2021.Bridges.jumpIntegralContinuityFromEnvelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:11:50.437918+00:00
-- url     : https://prove2.me/submissions/bd370c96-8e8f-414e-90da-67c20b2d425a

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_eb.hex_88.Thm_Noba2021_Bridges_uniformAffineJumpEnvelope
import Theorems.hex_0d.hex_a5.Thm_Noba2021_Bridges_cutoffEnvelopeIntegrable
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (μ : Measure ℝ) (hν : IsLevyMeasure μ) (f d k g : ℝ → ℝ)
    (hf : Cline1 f d) (hk : ContinuousOn k (Ioi 0)) (hb : LocBound k (Ioi 0))
    (hbig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1 ≤ |z|} μ)
    (hsmall : ∀ x₀ > 0, ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      IntegrableOn g {z : ℝ | |z| < r} μ ∧ ∀ x z, |x-x₀| < r → |z| < r →
        |jumpIntegrand f k x z| ≤ C*g z) :
    ContinuousOn (fun x => ∫ z, jumpIntegrand f k x z ∂μ) (Ioi 0) := by
  intro x₀ hx₀
  obtain ⟨r,C,hr,_,hGi,hs⟩ := hsmall x₀ hx₀
  obtain ⟨e,D,he,hD⟩ := hb x₀ hx₀
  let δ := min r (min x₀ e)
  have hδr : δ ≤ r := min_le_left _ _
  have hδe : δ ≤ e := (min_le_right _ _).trans (min_le_right _ _)
  have hδx : δ ≤ x₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ : 0 < δ := lt_min hr (lt_min hx₀ he)
  have hb' (x : ℝ) (hx : |x-x₀| < δ) : |k x| ≤ max 0 D := by
    have hh := abs_lt.mp hx
    have hx' : x ∈ Ioi (0 : ℝ) := show 0 < x by linarith [hh.1]
    have hx'' : x ∈ Ioo (x₀-e) (x₀+e) := ⟨by linarith [hh.1],by linarith [hh.2]⟩
    exact (hD x ⟨hx',hx''⟩).trans (le_max_right _ _)
  obtain ⟨hc,_,B,G,hB,hG,hgrowth⟩ := hf
  obtain ⟨K,_,hK⟩ := Noba2021.Bridges.uniformAffineJumpEnvelope f k x₀ δ B G (max 0 D)
      hB.le hG.le (le_max_left _ _) hδ.le (fun x => (hgrowth x).le) hb'
  have hEnv := Noba2021.Bridges.cutoffEnvelopeIntegrable μ hν r C K hr g hGi hbig
  refine continuousWithinAt_of_dominated (F := jumpIntegrand f k)
    (bound := fun z => if |z| < r then C*g z else K*(1+|z|)) ?_ ?_ hEnv ?_
  · exact Eventually.of_forall (fun x => by
      have ha : Measurable (fun z : ℝ => f (x+z)) := hc.measurable.comp
        (measurable_const.add measurable_id)
      have ht : Measurable (fun z : ℝ => if |z|<1 then k x*z else 0) :=
        Measurable.ite (measurableSet_lt measurable_abs measurable_const)
          (measurable_const.mul measurable_id) measurable_const
      have hx : Measurable (fun z : ℝ => f (x+z)-f x) := ha.sub measurable_const
      have hh : Measurable (jumpIntegrand f k x) := hx.sub ht
      exact hh.aestronglyMeasurable)
  · have hh : ∀ᶠ x in 𝓝[Ioi (0:ℝ)] x₀, |x-x₀| < δ := by
      have hb : ∀ᶠ x in 𝓝[Ioi (0:ℝ)] x₀, x ∈ Metric.ball x₀ δ :=
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x₀ hδ)
      exact hb.mono fun x hx => by
        change dist x x₀ < δ at hx
        simpa only [Real.dist_eq] using hx
    filter_upwards [hh] with x hx
    refine Eventually.of_forall (fun z => ?_)
    rw [Real.norm_eq_abs]
    by_cases hz : |z| < r
    · rw [if_pos hz]
      exact hs x z (hx.trans_le hδr) hz
    · rw [if_neg hz]
      exact hK x z hx
  · refine Eventually.of_forall (fun z => ?_)
    have ha : ContinuousWithinAt (fun x => f (x+z)) (Ioi 0) x₀ :=
      (hc.comp (continuous_id.add continuous_const)).continuousWithinAt
    have hb' : ContinuousWithinAt (fun x => f (x+z)-f x) (Ioi 0) x₀ :=
      ha.sub hc.continuousWithinAt
    by_cases hz : |z| < 1
    · have hmul : ContinuousWithinAt (fun x => k x*z) (Ioi 0) x₀ :=
        (hk x₀ hx₀).mul continuousWithinAt_const
      simp only [jumpIntegrand, if_pos hz]
      exact hb'.sub hmul
    · simp only [jumpIntegrand, if_neg hz,sub_zero]
      exact hb'
