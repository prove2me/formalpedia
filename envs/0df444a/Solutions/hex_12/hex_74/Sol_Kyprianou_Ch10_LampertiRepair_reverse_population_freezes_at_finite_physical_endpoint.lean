-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.reverse_population_freezes_at_finite_physical_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:50:24.449023+00:00
-- url     : https://prove2.me/submissions/d894dfa5-91de-495b-bb2b-80ec4f4698a2

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Order.LeftRightNhds
import Theorems.hex_de.hex_37.Thm_Kyprianou_Ch10_LampertiRepair_strict_occupation_inverse_at_flat_or_infinite_endpoint
import Theorems.hex_df.hex_c7.Thm_Kyprianou_Ch10_LampertiRepair_actual_population_occupation_tails_after_endpoint

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} (Y : Time → Ω → Mass) (w : Ω) (b : Time)
    (hBefore : ∀ t < b, Y t w ≠ 0 ∧ Y t w ≠ ⊤)
    (hRight : ∀ t < b, ContinuousWithinAt (Clock.occupation Y w) (Ici t) t)
    (hEnd : Y b w = 0 ∨ Y b w = ⊤)
    (hAbs : ∀ t ≥ b, Y t w = Y b w) :
    let A := Clock.occupation Y w
    let U (s : Time) := let θ := Clock.inverse A (s : Mass)
      if θ = ⊤ then 0 else Y θ.toNNReal w
    (∀ s : Time, (s : Mass) < A b → U s ≠ 0 ∧ U s ≠ ⊤) ∧
    (∀ s : Time, A b ≤ (s : Mass) → U s = Y b w) := by
  let A := Clock.occupation Y w
  let U (s : Time) := let θ := Clock.inverse A (s : Mass)
    if θ = ⊤ then 0 else Y θ.toNNReal w
  have hh (s : Time) :=
    Kyprianou.Ch10.LampertiRepair.strict_occupation_inverse_at_flat_or_infinite_endpoint Y w b s hRight
  have ht := Kyprianou.Ch10.LampertiRepair.actual_population_occupation_tails_after_endpoint Y w b hAbs
  constructor
  · intro s hs
    have H := ((hh s).1 hs).1
    have hf := ne_top_of_lt H
    have H' : (Clock.inverse A (s : Mass)).toNNReal < b := by
      rw [← ENNReal.coe_lt_coe,ENNReal.coe_toNNReal hf]
      exact H
    simpa only [U,hf,if_false] using hBefore _ H'
  · intro s hs
    by_cases hz : Y b w = 0
    · have hTop := ((hh s).2 hs).1 (ht.1 hz)
      simp [U,A,hTop,hz]
    · by_cases hi : Y b w = ⊤
      · have hb := ((hh s).2 hs).2 (ht.2 hi)
        simp [U,A,hb,hi]
      · exact False.elim (hEnd.elim hz hi)
