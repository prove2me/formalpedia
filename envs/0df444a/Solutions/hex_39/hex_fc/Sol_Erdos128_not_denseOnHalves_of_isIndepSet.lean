-- Prove2me | solution 1 for Erdos128.not_denseOnHalves_of_isIndepSet
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:47:41.892502+00:00
-- url     : https://prove2.me/submissions/63b2e94e-b5ef-497b-8c50-5c6337d93b23

import Mathlib
import Definitions.hex_b5.hex_5f.Def_E128_Basic

open Erdos128
open SimpleGraph
theorem solution {V : Type*} [Fintype V] {G : SimpleGraph V} {s : Set V}
    (hs : G.IsIndepSet s) (hcard : 2 * s.ncard + 1 ≥ Fintype.card V) : ¬ DenseOnHalves G := by
  intro hG
  have h0 : (G.induce s).edgeSet = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro h
      rw [mem_edgeSet] at h
      exact hs a.2 b.2 (fun hab => h.ne (Subtype.ext hab)) h
  have := hG s hcard
  simp [h0] at this
