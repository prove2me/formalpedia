-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.oppositeLevyDriftsIncompatible
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:28:32.488799+00:00
-- url     : https://prove2.me/submissions/cdfefffd-418f-46fa-9248-488f63e2ed0f

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_a9.hex_ac.Def_Kyprianou_Ch07_DriftOscillationObservables
import Definitions.hex_ec.hex_58.Def_Kyprianou_Ch07_LevyMeanAndTailTests
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) :
    ¬ (Kyprianou.Ch07.DriftsToNegInfinity P X ∧
       Kyprianou.Ch07.DriftsToPosInfinity P X) := by
  rintro ⟨hN,hP⟩
  have hfalse : ∀ᵐ w ∂P, False := by
    filter_upwards [hN,hP] with w hn hp
    obtain ⟨a,ha⟩ := eventually_atTop.1 (tendsto_atBot.1 hn (0:Real))
    obtain ⟨b,hb⟩ := eventually_atTop.1 (tendsto_atTop.1 hp (1:Real))
    have h1 := ha (max a b) (le_max_left _ _)
    have h2 := hb (max a b) (le_max_right _ _)
    linarith
  have hz : P = 0 := by simpa using hfalse
  have h := measure_univ (μ := P)
  rw [hz] at h
  simp at h
