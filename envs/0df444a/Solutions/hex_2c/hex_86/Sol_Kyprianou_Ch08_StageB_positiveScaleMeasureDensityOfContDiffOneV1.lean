-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.positiveScaleMeasureDensityOfContDiffOneV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:55:38.622102+00:00
-- url     : https://prove2.me/submissions/4c97137a-f13c-41b2-9eda-a240cc5d8db3

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (m : Measure ℝ) [IsFiniteMeasure m]
    (hW₀ : ContinuousOn W (Ici (0 : ℝ)))
    (hmono : MonotoneOn W (Ici (0 : ℝ)))
    (hW₁ : ContDiffOn ℝ 1 W (Ioi (0 : ℝ)))
    (hM : ∀ a b : ℝ, 0 ≤ a → a ≤ b → m (Ioc a b) = ENNReal.ofReal (W b - W a)) :
    let f := (Ioi (0 : ℝ)).indicator (deriv W)
    (∀ x : ℝ, 0 ≤ f x) ∧ Integrable f volume ∧
    m.restrict (Ioi 0) = volume.withDensity (fun x => ENNReal.ofReal (f x)) := by
  dsimp only
  let f := (Ioi (0 : ℝ)).indicator (deriv W)
  let U := fun x : ℝ => W (max 0 x)
  have hU : Monotone U := by
    intro a b hab
    have ha : max 0 a ∈ Ici (0 : ℝ) := by
      change 0 ≤ max 0 a
      exact le_max_left _ _
    have hb : max 0 b ∈ Ici (0 : ℝ) := by
      change 0 ≤ max 0 b
      exact le_max_left _ _
    exact hmono ha hb (max_le_max le_rfl hab)
  have hUW : EqOn U W (Ioi (0 : ℝ)) := by
    intro x hx
    exact congrArg W (max_eq_right (show 0 < x from hx).le)
  have hfpos (x : ℝ) : 0 ≤ f x := by
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · change 0 ≤ (Ioi (0 : ℝ)).indicator (deriv W) x
      rw [indicator_of_mem hx, ← hUW.deriv isOpen_Ioi hx]
      exact hU.deriv_nonneg
    · simp [f, indicator_of_notMem hx]
  have hfm : Measurable f := (measurable_deriv W).indicator measurableSet_Ioi
  have hmEq : m.restrict (Ioi 0) = volume.withDensity (fun x => ENNReal.ofReal (f x)) := by
    apply Measure.ext_of_Ioc
    intro a b hab
    rw [Measure.restrict_apply measurableSet_Ioc, withDensity_apply _ measurableSet_Ioc]
    have hden (x : ℝ) : ENNReal.ofReal (f x) = (Ioi (0 : ℝ)).indicator (fun y => ENNReal.ofReal (deriv W y)) x := by
      by_cases hx : x ∈ Ioi (0 : ℝ)
      · simp [f, indicator_of_mem hx]
      · simp [f, indicator_of_notMem hx]
    simp_rw [hden]
    rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
    have hinter : Ioc a b ∩ Ioi (0 : ℝ) = Ioc (max a 0) b := by
      ext x
      simp only [mem_inter_iff, mem_Ioc, mem_Ioi, max_lt_iff]
      tauto
    rw [inter_comm (Ioi (0 : ℝ)), hinter]
    by_cases hb : 0 < b
    · have hmaxnon : 0 ≤ max a 0 := le_max_right _ _
      have hmax : max a 0 ≤ b := max_le hab.le hb.le
      have hsub : Icc (max a 0) b ⊆ Ici (0 : ℝ) :=
        fun x hx => hmaxnon.trans hx.1
      have hInt : IntervalIntegrable (deriv W) volume (max a 0) b :=
        (hmono.mono (by simpa only [uIcc_of_le hmax] using hsub)).intervalIntegrable_deriv
      have hDeriv (x : ℝ) (hx : x ∈ Ioo (max a 0) b) : HasDerivAt W (deriv W x) x := by
        have hxp : 0 < x := hmaxnon.trans_lt hx.1
        exact ((hW₁.differentiableOn (by decide) x hxp).differentiableAt (Ioi_mem_nhds hxp)).hasDerivAt
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hmax
        (hW₀.mono hsub) hDeriv hInt
      rw [intervalIntegral.integral_of_le hmax] at hFTC
      have hn : 0 ≤ᵐ[volume.restrict (Ioc (max a 0) b)] deriv W := by
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with x hx
        have hxp : x ∈ Ioi (0 : ℝ) := hmaxnon.trans_lt hx.1
        simpa [f, indicator_of_mem hxp] using hfpos x
      rw [hM _ _ hmaxnon hmax, ← ofReal_integral_eq_lintegral_ofReal hInt.1 hn, hFTC]
    · have hh : Ioc (max a 0) b = ∅ := Ioc_eq_empty_of_le ((le_of_not_gt hb).trans (le_max_right _ _))
      simp [hh]
  refine ⟨hfpos, ⟨hfm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hfpos)).mpr ?_⟩, hmEq⟩
  have h := withDensity_apply (μ := (volume : Measure ℝ))
    (fun x => ENNReal.ofReal (f x)) MeasurableSet.univ
  rw [Measure.restrict_univ] at h
  rw [← h, ← hmEq]
  exact measure_lt_top _ _


