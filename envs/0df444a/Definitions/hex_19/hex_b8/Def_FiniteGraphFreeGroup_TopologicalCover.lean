-- Prove2me | Definitions.hex_19.hex_b8.Def_FiniteGraphFreeGroup_TopologicalCover
-- name    : FiniteGraphFreeGroup_TopologicalCover
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T14:04:56.266006+00:00
-- url     : https://prove2.me/theorems/19b848b2-dc2a-578b-9c77-c7cf38d2a131
-- title:
--   Topological Cover
-- statement:
--   Definitions and structural lemmas for Topological Cover, from Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz (Arthur742Ramos/GraphCoveringTheory; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Schreier index formula via finite covering graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean

import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_52.hex_e2.Def_FiniteGraphFreeGroup_Cover
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
namespace FiniteGraphFreeGroup
def graphHalf : I :=
  ⟨(1 : ℝ) / 2, by constructor <;> norm_num⟩
def graphVertexStarPre {V : Type u} [Quiver.{u} V] (v : V) :
    Set (graphRealizationPre V) := {x | match x with
      | Sum.inl w => graphVertexUnderlying w = v
      | Sum.inr z =>
          let e := graphEdgeUnderlying z.1
          (e.left = v ∧ z.2 < graphHalf) ∨
            (e.right = v ∧ graphHalf < z.2)}
def graphVertexStar {V : Type u} [Quiver.{u} V] (v : V) :
    Set (graphRealization V) :=
  graphRealizationQuotient '' graphVertexStarPre v
def graphEdgeInteriorPre {V : Type u} [Quiver.{u} V]
    (e : Quiver.Total V) : Set (graphRealizationPre V) :=
  {x | match x with
    | Sum.inl _ => False
    | Sum.inr z => z.1 = graphDiscreteEdge e ∧ z.2 ∈ Ioo (0 : I) 1}
def graphEdgeInterior {V : Type u} [Quiver.{u} V]
    (e : Quiver.Total V) : Set (graphRealization V) :=
  graphRealizationQuotient '' graphEdgeInteriorPre e
def graphRealizationInteriorLabel {V : Type u} [Quiver.{u} V]
    : graphRealizationPre V → Option (Quiver.Total V × I)
  | Sum.inl _ => none
  | Sum.inr z =>
      if z.2 = 0 ∨ z.2 = 1 then none
      else some (graphEdgeUnderlying z.1, z.2)
abbrev graphCoverRealization {V : Type u} [Quiver.{u} V] (root : V) :=
  graphRealization (graphCoverVertex root)
def graphCoverRealizationProjection {V : Type u} [Quiver.{u} V] (root : V) :
    graphCoverRealization root → graphRealization V :=
  graphRealizationMap (graphCoverProjection root)
def graphCoverRootVertex {V : Type u} [Quiver.{u} V] (root : V) :
    graphCoverVertex root :=
  ⟨root, 𝟙 _⟩
def graphCoverVertexOver {V : Type u} [Quiver.{u} V] (root v : V) :=
  {x : graphCoverVertex root // x.1 = v}
instance graphCoverVertexOver_topology {V : Type u} [Quiver.{u} V]
    (root v : V) : TopologicalSpace (graphCoverVertexOver root v) := ⊥
instance graphCoverVertexOver_discrete {V : Type u} [Quiver.{u} V]
    (root v : V) : DiscreteTopology (graphCoverVertexOver root v) := by
  exact discreteTopology_bot _
def graphCoverSymmetricFreeGroupoidMap {V : Type u} [Quiver.{u} V]
    (root : V) :
    (Quiver.Symmetrify (graphCoverVertex root)) ⥤q
      Quiver.FreeGroupoid V :=
  Quiver.Symmetrify.lift
    ((graphCoverProjection root) ⋙q (Quiver.FreeGroupoid.of V))
def graphCoverEdgeProjection {V : Type u} [Quiver.{u} V] (root : V)
    (d : Quiver.Total (graphCoverVertex root)) : Quiver.Total V :=
  ⟨d.left.1, d.right.1, d.hom.1⟩
def graphCoverEdgeOver {V : Type u} [Quiver.{u} V] (root : V)
    (e : Quiver.Total V) :=
  {d : Quiver.Total (graphCoverVertex root) //
    graphCoverEdgeProjection root d = e}
instance graphCoverEdgeOver_topology {V : Type u} [Quiver.{u} V]
    (root : V) (e : Quiver.Total V) :
    TopologicalSpace (graphCoverEdgeOver root e) := ⊥
instance graphCoverEdgeOver_discrete {V : Type u} [Quiver.{u} V]
    (root : V) (e : Quiver.Total V) :
    DiscreteTopology (graphCoverEdgeOver root e) := by
  exact discreteTopology_bot _
end FiniteGraphFreeGroup


