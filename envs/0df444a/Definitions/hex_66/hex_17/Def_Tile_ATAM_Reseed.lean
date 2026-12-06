-- Prove2me | Definitions.hex_66.hex_17.Def_Tile_ATAM_Reseed
-- name    : Tile_ATAM_Reseed
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:14:06.4378+00:00
-- url     : https://prove2.me/theorems/6617be9c-fdd1-497c-a2f5-86c99d3d604e
-- title:
--   Tile.ATAM.Reseed
-- statement:
--   Changing the distinguished seed of an aTAM system.
--
--   Definition layer of module `Tile.ATAM.Reseed` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/Reseed.lean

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
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Replace the distinguished seed by a finite legal state, leaving every
other component of the tile assembly system unchanged. -/
def reseed (S : System d Label) (newSeed : S.State)
    (hfinite : newSeed.1.support.Finite) : System d Label where
  glue := S.glue
  tileSet := S.tileSet
  seed := newSeed.1
  temperature := S.temperature
  temperature_pos := S.temperature_pos
  seed_finite := hfinite
  seed_isAssembly := newSeed.2.2.1
  seed_usesOnly := newSeed.2.1
  seed_stable := newSeed.2.2.2

namespace Reseed

variable (S : System d Label) (newSeed : S.State)
  (hfinite : newSeed.1.support.Finite)

/-- Regard a state of the reseeded system as a state of the original system.
The raw assembly is unchanged. -/
def toOriginalState (state : (S.reseed newSeed hfinite).State) : S.State :=
  ⟨state.1, state.2⟩

/-- Regard a state of the original system as a state of the reseeded system.
The raw assembly is unchanged. -/
def ofOriginalState (state : S.State) : (S.reseed newSeed hfinite).State :=
  ⟨state.1, state.2⟩

@[simp]
theorem toOriginalState_val (state : (S.reseed newSeed hfinite).State) :
    (toOriginalState S newSeed hfinite state).1 = state.1 := rfl

@[simp]
theorem ofOriginalState_val (state : S.State) :
    (ofOriginalState S newSeed hfinite state).1 = state.1 := rfl

@[simp]
theorem toOriginalState_ofOriginalState (state : S.State) :
    toOriginalState S newSeed hfinite
      (ofOriginalState S newSeed hfinite state) = state := by
  apply Subtype.ext
  rfl

@[simp]
theorem ofOriginalState_toOriginalState
    (state : (S.reseed newSeed hfinite).State) :
    ofOriginalState S newSeed hfinite
      (toOriginalState S newSeed hfinite state) = state := by
  apply Subtype.ext
  rfl

/-- The legal state spaces before and after reseeding are canonically
equivalent, with the identity map on raw assemblies. -/
def stateEquiv : (S.reseed newSeed hfinite).State ≃ S.State where
  toFun := toOriginalState S newSeed hfinite
  invFun := ofOriginalState S newSeed hfinite
  left_inv := ofOriginalState_toOriginalState S newSeed hfinite
  right_inv := toOriginalState_ofOriginalState S newSeed hfinite

/-- Reseeding does not change whether a tile can attach at a state. -/
@[simp]
theorem canAttach_iff (state : (S.reseed newSeed hfinite).State)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label)) :
    (S.reseed newSeed hfinite).CanAttach state p tile ↔
      S.CanAttach (toOriginalState S newSeed hfinite state) p tile :=
  Iff.rfl

/-- The inverse state embedding also preserves local attachment exactly. -/
@[simp]
theorem canAttach_ofOriginalState_iff (state : S.State)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label)) :
    (S.reseed newSeed hfinite).CanAttach
        (ofOriginalState S newSeed hfinite state) p tile ↔
      S.CanAttach state p tile :=
  Iff.rfl

/-- One-step production is invariant under the canonical state equivalence. -/
@[simp]
theorem oneStep_iff (before after : (S.reseed newSeed hfinite).State) :
    (S.reseed newSeed hfinite).OneStep before after ↔
      S.OneStep (toOriginalState S newSeed hfinite before)
        (toOriginalState S newSeed hfinite after) :=
  Iff.rfl

/-- One-step production is also preserved by the inverse state embedding. -/
@[simp]
theorem oneStep_ofOriginalState_iff (before after : S.State) :
    (S.reseed newSeed hfinite).OneStep
        (ofOriginalState S newSeed hfinite before)
        (ofOriginalState S newSeed hfinite after) ↔
      S.OneStep before after :=
  Iff.rfl

/-- Transport an omega trajectory of the reseeded system to the original
system, stage for stage. -/
def omegaToOriginal {initial : (S.reseed newSeed hfinite).State}
    (run : (S.reseed newSeed hfinite).OmegaSequence initial) :
    S.OmegaSequence (toOriginalState S newSeed hfinite initial) where
  state n := toOriginalState S newSeed hfinite (run.state n)
  start := congrArg (toOriginalState S newSeed hfinite) run.start
  step n := (oneStep_iff S newSeed hfinite _ _).mp (run.step n)

/-- Transport an original omega trajectory into the reseeded system, stage
for stage. -/
def omegaOfOriginal {initial : S.State} (run : S.OmegaSequence initial) :
    (S.reseed newSeed hfinite).OmegaSequence
      (ofOriginalState S newSeed hfinite initial) where
  state n := ofOriginalState S newSeed hfinite (run.state n)
  start := congrArg (ofOriginalState S newSeed hfinite) run.start
  step n := (oneStep_ofOriginalState_iff S newSeed hfinite _ _).mpr (run.step n)

end Reseed

end System

end ATAM

end Tile


