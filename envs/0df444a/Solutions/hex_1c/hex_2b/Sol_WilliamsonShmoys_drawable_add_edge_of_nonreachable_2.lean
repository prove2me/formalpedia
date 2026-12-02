-- Prove2me | solution 2 for WilliamsonShmoys.drawable_add_edge_of_nonreachable
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:00:51.773049+00:00
-- url     : https://prove2.me/submissions/0204f640-f9e0-47b4-9333-4a29ad83e8b2

import Theorems.hex_a0.hex_18.Thm_WilliamsonShmoys_planar_drawable_edge_upper_bound
import Theorems.hex_45.hex_4b.Thm_WilliamsonShmoys_exists_planar_tight_supergraph
import Theorems.hex_d3.hex_83.Thm_WilliamsonShmoys_planar_augment_unreachable_pair_e285668e
import Theorems.hex_64.hex_0a.Thm_WilliamsonShmoys_connected_planar_drawing_euler_formula
import Theorems.hex_e9.hex_97.Thm_WilliamsonShmoys_hasPlanarDrawingOn_of_le
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib
import Mathlib.Tactic

set_option maxHeartbeats 400000

open WilliamsonShmoys

set_option autoImplicit false
theorem _root_.solution
    {V : Type} [Fintype V] [LinearOrder V] (H : SimpleGraph V)
    (hdraw : HasPlanarDrawingOn H) {u v : V}
    (huv : ¬ H.Reachable u v) :
    ∃ K : SimpleGraph V, H ≤ K ∧ HasPlanarDrawingOn K ∧ K ≠ H  := by
  classical
  have hne_uv_ : u ≠ v := fun e => huv (e ▸ SimpleGraph.Reachable.refl _)
  obtain ⟨M, m1, m2, m3⟩ := WilliamsonShmoys.planar_augment_unreachable_pair_e285668e H hdraw u v hne_uv_ huv
  refine ⟨M, ?_⟩
  repeat' apply And.intro
  all_goals first
    | assumption
    | exact lt_of_le_of_ne m1 (Ne.symm m2)
    | exact (lt_of_le_of_ne m1 (Ne.symm m2))
    | (intro h; exact m2 (le_antisymm h m1))
    | exact Ne.symm m2
    | exact fun a b h => m1 h
    | exact SimpleGraph.edgeSet_mono m1
    | exact SimpleGraph.edgeSet_ssubset_edgeSet.2 (lt_of_le_of_ne m1 (Ne.symm m2))
    | exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono m1) (Set.toFinite _)
    | exact Finset.card_le_card (SimpleGraph.edgeFinset_mono m1)
    | (intro h; exact m2 (le_antisymm h m1))

