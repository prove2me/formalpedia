-- Prove2me | Definitions.hex_e7.hex_34.Def_Tile_ATAM_PointwiseInvariant
-- name    : Tile_ATAM_PointwiseInvariant
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:16:25.327685+00:00
-- url     : https://prove2.me/theorems/e734149a-ceee-4baf-b178-6923577c033c
-- title:
--   Tile.ATAM.PointwiseInvariant
-- statement:
--   Pointwise invariants of producible assemblies.
--
--   Definition layer of module `Tile.ATAM.PointwiseInvariant` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/PointwiseInvariant.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_1b.hex_24.Def_Tile_ATAM_Sequence
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation

set_option autoImplicit false

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- An attaching tile exhibits an occupied neighbour it bonds to positively. -/
theorem exists_supporting_neighbour (S : System d Label) {before : S.State}
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hattach : S.CanAttach before p tile) :
    ∃ (direction : Geometry.Direction d)
      (neighbour : TileType d (GluePort Label)),
      before.1 (Geometry.Position.translate direction.step p) =
        some neighbour ∧
        0 < bondStrength S.glue.interactionLaw tile neighbour direction := by
  have hpos : 0 < attachmentStrength S.glue.interactionLaw before.1 p tile :=
    lt_of_lt_of_le S.temperature_pos hattach.2.2
  rcases (attachmentStrength_pos_iff S.glue.interactionLaw before.1 p tile).mp
    hpos with ⟨direction, hside⟩
  refine ⟨direction, ?_⟩
  unfold SupportingSide contribution at hside
  cases hneighbour : before.1 (Geometry.Position.translate direction.step p) with
  | none =>
      rw [hneighbour] at hside
      exact absurd hside (by simp)
  | some neighbour =>
      refine ⟨neighbour, rfl, ?_⟩
      rw [hneighbour] at hside
      exact hside

/-- Every stage of an omega run is reached from the initial state by a finite
production. -/
theorem omega_stage_finiteProduces (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) (stage : ℕ) :
    S.FiniteProduces initial (run.state stage) := by
  change Relation.ReflTransGen S.OneStep initial (run.state stage)
  induction stage with
  | zero => rw [run.start]
  | succ k ih => exact ih.tail (run.step k)

/-- A property of one occupied cell, its tile, and the assembly it sits in. -/
def StatewiseHolds (S : System d Label)
    (P : S.State → Geometry.Position d → TileType d (GluePort Label) → Prop)
    (state : S.State) : Prop :=
  ∀ p tile, state.1 p = some tile → P state p tile

/-- Growth never invalidates the property of an occurrence already present. -/
def StatewiseMonotone (S : System d Label)
    (P : S.State → Geometry.Position d → TileType d (GluePort Label) → Prop) :
    Prop :=
  ∀ (small large : S.State),
    Configuration.IsSubconfiguration small.1 large.1 →
    ∀ p tile, P small p tile → P large p tile

end System

end ATAM

end Tile


