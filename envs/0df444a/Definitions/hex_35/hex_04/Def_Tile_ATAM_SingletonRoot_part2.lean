-- Prove2me | Definitions.hex_35.hex_04.Def_Tile_ATAM_SingletonRoot_part2
-- name    : Tile_ATAM_SingletonRoot_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:28:00.287807+00:00
-- url     : https://prove2.me/theorems/35041374-e502-44da-b70a-6dc2b15ddaa9
-- title:
--   Tile.ATAM.SingletonRoot (part 2)
-- statement:
--   Replacing a finite temperature-one seed by one root tile.
--
--   Part 2 of the definition layer of module `Tile.ATAM.SingletonRoot` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/SingletonRoot.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_79.hex_a1.Def_Tile_ATAM_SingletonRoot
import Definitions.hex_66.hex_17.Def_Tile_ATAM_Reseed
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

namespace SingletonRoot

variable {d : ℕ} {Label : Type*}

variable [DecidableEq Label]

/-- The singleton root is a subconfiguration of the original seed whenever
the advertised root tile occurs there. -/
theorem raw_le_seed (T : System d Label) {root : Geometry.Position d}
    {tile : TileType d (GluePort Label)} (hroot : T.seed root = some tile) :
    Configuration.IsSubconfiguration (raw root tile) T.seed := by
  intro p candidate hcandidate
  by_cases hpr : p = root
  · subst p
    have htile : tile = candidate :=
      Configuration.value_unique (raw_root root tile) hcandidate
    simpa [htile] using hroot
  · rw [raw_of_ne tile hpr] at hcandidate
    contradiction

/-- Package an occupied seed tile as a legal singleton state of the original
temperature-one system. -/
def state (T : System d Label) (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hroot : T.seed root = some tile) : T.State := by
  refine ⟨raw root tile, ?_⟩
  refine ⟨?_, raw_isAssembly root tile, ?_⟩
  · intro p candidate hcandidate
    exact T.seed_usesOnly p candidate (raw_le_seed T hroot p candidate hcandidate)
  · have hstableOne :
        Stable 1 T.glue.interactionLaw (raw root tile) :=
      stable_one_of_bindingConnected
        (raw_bindingConnected T.glue.interactionLaw root tile)
    unfold TemperatureOne at htemperature
    simpa only [htemperature] using hstableOne

/-- The packaged singleton state's raw assembly is the singleton construction. -/
@[simp]
theorem state_val (T : System d Label) (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hroot : T.seed root = some tile) :
    (state T htemperature hroot).1 = raw root tile := rfl

/-- The singleton legal state has finite support. -/
theorem state_finite (T : System d Label) (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hroot : T.seed root = some tile) :
    (state T htemperature hroot).1.support.Finite := by
  rw [state_val, raw_support]
  exact Set.finite_singleton root

/-- Reseed a temperature-one system at one occupied tile of its original
seed.  Glue physics, tile inventory, and temperature are definitionally
unchanged. -/
def system (T : System d Label) (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) : System d Label :=
  T.reseed (state T htemperature hroot) (state_finite T htemperature hroot)

/-- The state space of the singleton-rooted system is canonically equivalent
to the original state space, with the identity map on raw assemblies. -/
def stateEquiv (T : System d Label) (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) :
    (system T htemperature hroot).State ≃ T.State :=
  Reseed.stateEquiv T (state T htemperature hroot)
    (state_finite T htemperature hroot)

/-- The original seed, transported through the identity-on-assemblies state
equivalence, is a legal state of the singleton-rooted system. -/
def originalSeedState (T : System d Label)
    (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) :
    (system T htemperature hroot).State :=
  Reseed.ofOriginalState T (state T htemperature hroot)
    (state_finite T htemperature hroot) T.seedState

end SingletonRoot

end System

end ATAM

end Tile


