-- Prove2me | solution 1 for Besicovitch.isCompact_connectedComponentIn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:11:47.894311+00:00
-- url     : https://prove2.me/submissions/8890f307-ebb7-4cc5-b72f-9127c9990691

module
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Definitions.hex_42.hex_ed.Def_Besicovitch_Topology_ConnectedComponent

set_option autoImplicit false
@[expose] public section
public section
open Set
open Besicovitch
namespace Besicovitch
theorem _root_.solution {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (x : X) : IsCompact (connectedComponentIn K x) := by
  by_cases hx : x ∈ K
  · rw [connectedComponentIn_eq_image hx]
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  · rw [connectedComponentIn_eq_empty hx]
    exact isCompact_empty
end Besicovitch
