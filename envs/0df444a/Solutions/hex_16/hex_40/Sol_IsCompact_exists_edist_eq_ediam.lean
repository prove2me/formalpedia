-- Prove2me | solution 1 for IsCompact.exists_edist_eq_ediam
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:18:34.191057+00:00
-- url     : https://prove2.me/submissions/fee87426-d33a-44af-a695-bf68cc26b08e

module
public import Definitions.hex_c0.hex_ee.Def_Besicovitch_Geometry_CompactConvexHull
public import Definitions.hex_2c.hex_c5.Def_Besicovitch_Rectifiability_Continuum
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Mathlib.Analysis.Convex.Hull
public import Definitions.hex_42.hex_ed.Def_Besicovitch_Topology_ConnectedComponent
public import Definitions.hex_e0.hex_a0.Def_Besicovitch_Rectifiability_HoleMerging
public import Mathlib.Topology.MetricSpace.Closeds
public import Definitions.hex_c3.hex_1c.Def_Besicovitch_Rectifiability_ContinuumSurgery

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
namespace Besicovitch
namespace _root_.IsCompact
theorem _root_.solution {X : Type*} [MetricSpace X] {C : Set X}
    (hC : IsCompact C) (hCne : C.Nonempty) :
    ∃ x ∈ C, ∃ y ∈ C, edist x y = Metric.ediam C := by
  obtain ⟨p, hpC, hpmax⟩ := (hC.prod hC).exists_isMaxOn (hCne.prod hCne)
    continuous_dist.continuousOn
  have hdist : dist p.1 p.2 = Metric.diam C := by
    apply le_antisymm (Metric.dist_le_diam_of_mem hC.isBounded hpC.1 hpC.2)
    apply Metric.diam_le_of_forall_dist_le dist_nonneg
    intro x hx y hy
    exact @hpmax (x, y) ⟨hx, hy⟩
  exact ⟨p.1, hpC.1, p.2, hpC.2, by
    rw [edist_dist, hdist, Metric.diam,
      ENNReal.ofReal_toReal hC.isBounded.ediam_ne_top]⟩
end _root_.IsCompact
end Besicovitch
