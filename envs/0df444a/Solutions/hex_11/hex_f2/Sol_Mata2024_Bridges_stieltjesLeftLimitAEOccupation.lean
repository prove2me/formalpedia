-- Prove2me | solution 1 for Mata2024.Bridges.stieltjesLeftLimitAEOccupation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:30:49.679238+00:00
-- url     : https://prove2.me/submissions/4451f182-22ad-4833-abfd-6d8c06dc8b0c

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (A : StieltjesFunction ℝ) (f : ℝ≥0→ℝ) (h : ∀ t : ℝ≥0,A t = f t) :
    ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)),
      leftLim (fun s : ℝ => f s.toNNReal) t = f t.toNNReal := by
  have h1 : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ {x | leftLim A x ≠ A x} :=
    A.countable_leftLim_ne.ae_notMem volume
  have h2 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by
    simpa using (Set.countable_singleton (0:ℝ)).ae_notMem volume
  filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae h2, ae_restrict_mem measurableSet_Ici] with t ht ht0 htm
  have htm : (0:ℝ) < t := lt_of_le_of_ne htm (Ne.symm ht0)
  have hev : (fun s : ℝ => f s.toNNReal) =ᶠ[𝓝[<] t] A := by
    have : ∀ᶠ s in 𝓝[<] t, 0 < s := by
      exact nhdsWithin_le_nhds (eventually_gt_nhds htm)
    filter_upwards [this] with s hs
    rw [← h s.toNNReal, Real.coe_toNNReal _ hs.le]
  have e : leftLim A t = A t := by simpa using ht
  rw [← h, Real.coe_toNNReal _ htm.le, ← e]
  exact leftLim_eq_of_tendsto ((A.mono.tendsto_leftLim t).congr' hev.symm)
