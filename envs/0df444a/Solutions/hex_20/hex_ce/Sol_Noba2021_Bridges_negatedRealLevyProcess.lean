-- Prove2me | solution 1 for Noba2021.Bridges.negatedRealLevyProcess
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:52:07.713113+00:00
-- url     : https://prove2.me/submissions/98d9bad2-a811-4489-9cae-f9c022aace4f

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hX : IsRealLevyProcess P X) :
    IsRealLevyProcess P (fun t ω => -X t ω) := by
  refine ⟨fun t => (hX.1 t).neg, hX.2.1.mono (fun ω ho => by change -X 0 ω = 0; rw [ho,neg_zero]),?_,?_,?_⟩
  · intro s t
    have H := congrArg (Measure.map (fun x : ℝ => -x)) (hX.2.2.1 s t)
    have hm : Measurable (fun ω => X (s+t) ω-X s ω) := (hX.1 _).sub (hX.1 _)
    rw [Measure.map_map measurable_neg hm,Measure.map_map measurable_neg (hX.1 t)] at H
    simpa only [Function.comp_def,neg_sub,neg_sub_neg] using H
  · intro n times hs A hA
    have H := hX.2.2.2.1 n times hs (fun i => (fun x : ℝ => -x) ⁻¹' A i)
      (fun i => measurable_neg (hA i))
    simpa only [mem_preimage,neg_sub,neg_sub_neg] using H
  · filter_upwards [hX.2.2.2.2] with ω ho
    intro t
    refine ⟨(ho t).1.neg,?_⟩
    rcases (ho t).2 with h | ⟨l,hl⟩
    · exact Or.inl h
    · exact Or.inr ⟨-l,hl.neg⟩
