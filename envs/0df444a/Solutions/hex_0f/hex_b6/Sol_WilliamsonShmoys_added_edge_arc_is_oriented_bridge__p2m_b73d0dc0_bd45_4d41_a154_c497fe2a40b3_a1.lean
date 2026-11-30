-- Prove2me | solution 1 for WilliamsonShmoys.added_edge_arc_is_oriented_bridge__p2m_b73d0dc0_bd45_4d41_a154_c497fe2a40b3_a1
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:16:02.592417+00:00
-- url     : https://prove2.me/submissions/7f14c902-2cf7-420f-b772-4cf285b9b6c5

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib
import Mathlib.Tactic


open WilliamsonShmoys
set_option autoImplicit false
theorem _root_.solution
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V) (u v : V)
    (p : V → ℝ × ℝ) (arc : V → V → ℝ → ℝ × ℝ)
    (hp : Function.Injective p)
    (hAugEdge : ∀ a b, a < b →
      (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj a b →
        ContinuousOn (arc a b) (Set.Icc 0 1) ∧
        Set.InjOn (arc a b) (Set.Icc 0 1) ∧
        arc a b 0 = p a ∧ arc a b 1 = p b ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w, arc a b t ≠ p w)
    (hnot : ¬ H.Reachable u v) :
    let bridge : ℝ → ℝ × ℝ := if u < v then arc u v else fun t => arc v u (1 - t)
    ContinuousOn bridge (Set.Icc (0 : ℝ) 1) ∧
    Set.InjOn bridge (Set.Icc 0 1) ∧
    bridge 0 = p u ∧ bridge 1 = p v ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w, bridge t ≠ p w  := by
  intro bridge
  have hne : u ≠ v := fun h => hnot (h ▸ SimpleGraph.Reachable.refl _)
  have rv : Set.MapsTo (fun t : ℝ => 1 - t) (Set.Icc 0 1) (Set.Icc 0 1) :=
    fun t ht => ⟨by dsimp only; linarith [ht.2], by dsimp only; linarith [ht.1]⟩
  by_cases h : u < v
  · have e : bridge = arc u v := if_pos h
    rw [e]
    exact hAugEdge u v h (Or.inr ⟨rfl, hne⟩)
  · have h' : v < u := lt_of_le_of_ne (not_lt.1 h) hne.symm
    have e : bridge = fun t => arc v u (1 - t) := if_neg h
    rw [e]
    obtain ⟨c1, c2, c3, c4, c5⟩ := hAugEdge v u h' (Or.inr ⟨Sym2.eq_swap, hne.symm⟩)
    refine ⟨c1.comp (continuous_const.sub continuous_id).continuousOn rv, ?_, by simpa using c4, by simpa using c3,
      fun t ht w => c5 (1-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ w⟩
    intro s hs t ht he
    have := c2 (rv hs) (rv ht) he
    linarith

