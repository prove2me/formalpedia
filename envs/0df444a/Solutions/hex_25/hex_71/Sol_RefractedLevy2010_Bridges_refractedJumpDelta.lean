-- Prove2me | solution 1 for RefractedLevy2010.Bridges.refractedJumpDelta
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:40:46.44449+00:00
-- url     : https://prove2.me/submissions/824cbccd-0a13-4d78-8119-34f577990839

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (δ b x : ℝ)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
      U t ω-leftValue U t ω =
        X.X t ω-Function.leftLim (fun s => X.X s ω) t := by
  filter_upwards [hU.2.2] with ω he
  let f : ℝ → ℝ := fun s => if b < U s.toNNReal ω then 1 else 0
  have hu : Measurable (fun s : ℝ => U s.toNNReal ω) :=
    hU.2.1.1.comp (measurable_real_toNNReal.prodMk measurable_const)
  have hf : Measurable f :=
    measurable_const.ite (measurableSet_lt measurable_const hu) measurable_const
  have hi (y z : ℝ) : IntervalIntegrable f volume y z :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hf.aestronglyMeasurable
      (Eventually.of_forall fun s => by by_cases hs : b < U s.toNNReal ω <;> simp [f,hs])
  let C : ℝ≥0 → ℝ := fun s => δ * ∫ r in (0 : ℝ)..(s : ℝ), f r
  have hc : Continuous C :=
    continuous_const.mul ((intervalIntegral.continuous_primitive hi 0).comp continuous_subtype_val)
  intro t ht
  obtain ⟨l,hl⟩ := X.leftLim ω t ht
  haveI : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have hC : Tendsto C (𝓝[<] t) (𝓝 (C t)) := hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hUlim : Tendsto (fun s => U s ω) (𝓝[<] t) (𝓝 (x+l-C t)) :=
    ((hl.const_add x).sub hC).congr fun s => (he s).symm
  have hleft : leftValue U t ω = x+l-C t := by
    rw [leftValue,if_neg ht.ne',hUlim.liminf_eq]
  rw [hleft,leftLim_eq_of_tendsto hl,he t]
  change x + X.X t ω-C t - (x+l-C t) = _
  ring
