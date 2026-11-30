-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.negRealLevyProcessV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:18:06.174592+00:00
-- url     : https://prove2.me/submissions/2dd0f159-1429-4465-983c-c6d0f371d470

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

/-- The reflected real Lévy process retains all Chapter 6 process properties. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X) :
    Kyprianou.Ch06.IsRealLevyProcess P (fun t w => - X t w) := by
  obtain ⟨hm, hz, hs, hi, hc⟩ := hX
  refine ⟨fun t => (hm t).neg, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hz] with w hw
    simp [hw]
  · intro s t
    change Measure.map (fun w => - X (s+t) w - - X s w) P =
      Measure.map (fun w => - X t w) P
    simp only [neg_sub_neg]
    have hh := congrArg (Measure.map (fun x : Real => -x)) (hs s t)
    have hneg : Measurable (fun x : Real => -x) := measurable_neg
    have hsub : Measurable (fun w => X (s+t) w - X s w) := (hm (s+t)).sub (hm s)
    rw [Measure.map_map hneg hsub, Measure.map_map hneg (hm t)] at hh
    change Measure.map (fun w => -(X (s+t) w - X s w)) P =
      Measure.map (fun w => -X t w) P at hh
    simpa only [neg_sub] using hh
  · intro n ts ht A hA
    let B : Fin n → Set Real := fun i => (fun x : Real => -x) ⁻¹' A i
    have hB : ∀ i, MeasurableSet (B i) := fun i => measurable_neg (hA i)
    simpa only [B, Set.mem_preimage, neg_sub, neg_sub_neg] using hi n ts ht B hB
  · filter_upwards [hc] with w hw
    intro t
    obtain ⟨hr, hl⟩ := hw t
    refine ⟨hr.neg, ?_⟩
    rcases hl with ht | ⟨a, ha⟩
    · exact Or.inl ht
    · exact Or.inr ⟨-a, ha.neg⟩
