-- Prove2me | solution 1 for Sublemma.Combinatorics.GraphCounting.cnt_iso
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T05:26:27.423415+00:00
-- url     : https://prove2.me/submissions/365afcfb-0a6a-496d-bdb9-92ef6ce205b7

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.BigOperators
import Definitions.hex_82.hex_c0.Def_Sublemma_GraphCounting_cnt

open Sublemma.Combinatorics.GraphCounting

theorem solution {V W C A : Type*} [Fintype V] [Fintype W] [Fintype C] [CommSemiring A]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (R : C → C → Prop)
    (w : C → A) : cnt G R w = cnt H R w := by
  classical
  unfold cnt
  refine Fintype.sum_equiv (φ.toEquiv.arrowCongr (Equiv.refl C)) _ _ ?_
  intro f
  have ok : (∀ u v, G.Adj u v → R (f u) (f v)) ↔
      (∀ u v, H.Adj u v → R (f (φ.symm u)) (f (φ.symm v))) := by
    constructor
    · exact fun h u v huv => h _ _ (φ.symm.map_adj_iff.mpr huv)
    · intro h u v huv
      simpa using h (φ u) (φ v) (φ.map_adj_iff.mpr huv)
  have weight : ∏ v, w (f v) = ∏ v, w (f (φ.symm v)) := by
    refine Fintype.prod_equiv φ.toEquiv _ _ ?_
    intro v
    change w (f v) = w (f (φ.symm (φ v)))
    simp
  rw [weight, if_congr ok rfl rfl]
  rfl
