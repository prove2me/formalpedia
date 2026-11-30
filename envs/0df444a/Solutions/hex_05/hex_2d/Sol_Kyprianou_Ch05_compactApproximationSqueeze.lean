-- Prove2me | solution 1 for Kyprianou.Ch05.compactApproximationSqueeze
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T15:59:27.3688+00:00
-- url     : https://prove2.me/submissions/f64538af-1ab6-4c5a-b9f1-ba03131b522c

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

theorem solution
    {I : Type} (l : Filter I) (f : I → Real) (a : Real)
    (h : ∀ ε : Real, 0 < ε → ∃ (g : I → Real) (b : Real),
      Tendsto g l (nhds b) ∧
      (∀ᶠ i in l, |f i - g i| ≤ ε) ∧ |a-b| ≤ ε) :
    Tendsto f l (nhds a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨g,b,hg,hfg,hab⟩ := h (ε/4) (by positivity)
  filter_upwards [hfg, Metric.tendsto_nhds.mp hg (ε/4) (by positivity)] with i hi hj
  rw [Real.dist_eq] at hj ⊢
  rw [abs_le] at hi hab
  rw [abs_lt] at hj ⊢
  constructor <;> linarith
