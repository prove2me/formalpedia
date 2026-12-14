-- Prove2me | solution 1 for WitnessExpansion.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:42:11.694481+00:00
-- url     : https://prove2.me/submissions/72b5a9f1-bf72-4a29-ae89-edf8d3b6ae03

import Mathlib
import Definitions.hex_c0.hex_7a.Def_WitnessExpansion_Framework

set_option autoImplicit false

open Matrix MeasureTheory WitnessExpansion

theorem solution {D : Type} [Fintype D] [DecidableEq D] (G : Subgroup (unitaryGroup D ℂ))
    (hG : IsClosed (G : Set (unitaryGroup D ℂ))) (V : Set (unitaryGroup D ℂ)) (hV : IsOpen V)
    (hne : (V ∩ (G : Set (unitaryGroup D ℂ))).Nonempty) :
    0 < haarProb G (V ∩ (G : Set (unitaryGroup D ℂ))) := by
  have hsub : G.topologicalClosure ≤ G := G.topologicalClosure_minimal le_rfl hG
  have hpre : (Subtype.val : G.topologicalClosure → unitaryGroup D ℂ) ⁻¹'
      (V ∩ (G : Set (unitaryGroup D ℂ))) = Subtype.val ⁻¹' V := by
    ext x
    exact and_iff_left (hsub x.property)
  rw [haarProb, Measure.map_apply measurable_subtype_coe
    (hV.measurableSet.inter hG.measurableSet), hpre]
  obtain ⟨x, hxV, hxG⟩ := hne
  exact (hV.preimage continuous_subtype_val).measure_pos _
    ⟨⟨x, G.le_topologicalClosure hxG⟩, hxV⟩
