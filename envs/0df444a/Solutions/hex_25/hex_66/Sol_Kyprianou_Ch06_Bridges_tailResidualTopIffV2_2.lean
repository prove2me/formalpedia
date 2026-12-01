-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailResidualTopIffV2
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:11:27.586306+00:00
-- url     : https://prove2.me/submissions/ec5442b1-11ee-4d4a-be96-34e233288019

import Mathlib
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution {Omega : Type} [MeasurableSpace Omega] (life : Omega → WithTop NNReal) (s : NNReal) (w : Omega) : ((if life w = ⊤ then (⊤ : WithTop NNReal) else ((((life w).untopD 0 - s : NNReal)) : WithTop NNReal)) = ⊤) ↔ life w = ⊤ := by
  by_cases h : life w = ⊤
  · simp [h]
  · rw [if_neg h]
    exact ⟨fun h' => absurd h' WithTop.coe_ne_top, fun h' => absurd h' h⟩
