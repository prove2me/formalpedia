-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.lateInverseClockGeometryV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:24:16.545133+00:00
-- url     : https://prove2.me/submissions/a956e749-2e43-479b-8482-1222ca8d3260

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false

/-- The first strict clock increase after a given time is no earlier than
that time, and it is finite whenever the clock has not reached a ceiling. -/
theorem solution {Omega : Type} (L : NNReal → Omega → NNReal)
    (w : Omega) (hm : Monotone (fun t => L t w)) (n : NNReal) :
    (n : WithTop NNReal) ≤ excursionInverseClockV2 L (L n w) w ∧
    ((¬ ∃ t : NNReal, ∀ s, L s w ≤ L t w) →
      excursionInverseClockV2 L (L n w) w ≠ ⊤) := by
  constructor
  · unfold excursionInverseClockV2
    apply le_sInf
    rintro _ ⟨v, hv, rfl⟩
    exact WithTop.coe_le_coe.mpr (le_of_not_gt (fun hvn =>
      (not_lt_of_ge (hm hvn.le)) hv))
  · intro hn
    have h : ∃ v, L n w < L v w := by
      by_contra! h
      exact hn ⟨n, h⟩
    obtain ⟨v, hv⟩ := h
    intro ht
    have hle : excursionInverseClockV2 L (L n w) w ≤ (v : WithTop NNReal) :=
      sInf_le ⟨v, hv, rfl⟩
    rw [ht] at hle
    exact (not_le_of_gt (WithTop.coe_lt_top v)) hle
