-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.boundaryGradient
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:51:19.922242+00:00
-- url     : https://prove2.me/submissions/ec4579b6-becf-4472-99db-9a6de2ade1a2

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (f : ℝ → ℝ) (hreg : VerificationRegular L f)
    (hgrad : ∀ x > 0, 1 ≤ deriv f x) :
    ∀ x ≥ 0, 1 ≤ boundaryDeriv f x := by
  intro x hx
  rcases hx.eq_or_lt with rfl | hx
  · rw [boundaryDeriv,if_pos rfl]
    have hc : ContinuousOn (derivWithin f (Ici (0:ℝ))) (Ici 0) :=
      hreg.2.1.continuousOn_derivWithin (uniqueDiffOn_Ici 0) (by norm_num)
    have ht : Tendsto (derivWithin f (Ici (0:ℝ))) (𝓝[>] (0:ℝ))
        (𝓝 (derivWithin f (Ici 0) 0)) :=
      (hc 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hy)]
    exact hgrad _ hy
  · simpa only [boundaryDeriv,if_neg hx.ne'] using hgrad x hx
