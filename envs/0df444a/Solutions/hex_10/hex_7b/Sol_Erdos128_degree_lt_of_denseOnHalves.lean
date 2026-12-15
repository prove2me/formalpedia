-- Prove2me | solution 1 for Erdos128.degree_lt_of_denseOnHalves
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:49:31.859652+00:00
-- url     : https://prove2.me/submissions/fc65f694-606b-4926-9810-9a3c7bd2ba2b

import Mathlib
import Definitions.hex_b5.hex_5f.Def_E128_Basic
import Theorems.hex_39.hex_fc.Thm_Erdos128_not_denseOnHalves_of_isIndepSet

open Erdos128
open SimpleGraph
theorem solution {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hfree : G.CliqueFree 3) (hG : DenseOnHalves G) (v : V) :
    2 * G.degree v + 1 < Fintype.card V := by
  by_contra h
  replace h := not_lt.mp h
  apply not_denseOnHalves_of_isIndepSet _ (s := G.neighborSet v) _ hG
  · intro a ha b hb hab hadj
    exact hfree {v, a, b} (by
      rw [is3Clique_triple_iff]
      exact ⟨ha, hb, hadj⟩)
  · have : (G.neighborSet v).ncard = G.degree v := by
      rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
    omega
