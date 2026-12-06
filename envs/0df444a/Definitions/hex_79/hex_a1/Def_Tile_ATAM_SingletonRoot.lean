-- Prove2me | Definitions.hex_79.hex_a1.Def_Tile_ATAM_SingletonRoot
-- name    : Tile_ATAM_SingletonRoot
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:30:57.63235+00:00
-- url     : https://prove2.me/theorems/79a120aa-206b-40e4-b21a-db27efd48e3d
-- title:
--   Tile.ATAM.SingletonRoot
-- statement:
--   Replacing a finite temperature-one seed by one root tile.
--
--   Definition layer of module `Tile.ATAM.SingletonRoot` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/ATAM/SingletonRoot.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_7d.hex_28.Def_Tile_ATAM_Connectivity
import Definitions.hex_19.hex_b8.Def_Tile_ATAM_Replay
import Definitions.hex_1b.hex_24.Def_Tile_ATAM_Sequence
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card

namespace Tile

namespace ATAM

namespace System

namespace SingletonRoot

variable {d : ℕ} {Label : Type*}

/-- The raw singleton containing `tile` at `root`. -/
def raw (root : Geometry.Position d) (tile : TileType d (GluePort Label)) :
    RawAssembly d (GluePort Label) :=
  Configuration.empty.place root tile

/-- The support of the raw root assembly is exactly its root cell. -/
@[simp]
theorem raw_support (root : Geometry.Position d)
    (tile : TileType d (GluePort Label)) :
    (raw root tile).support = {root} := by
  rw [raw, Configuration.support_place]
  simp [Configuration.support, Configuration.empty]

/-- A raw root assembly contains its advertised tile at the root. -/
@[simp]
theorem raw_root (root : Geometry.Position d)
    (tile : TileType d (GluePort Label)) :
    raw root tile root = some tile := by
  simp [raw, Configuration.place]

/-- A raw root assembly is empty away from its root. -/
theorem raw_of_ne {root p : Geometry.Position d}
    (tile : TileType d (GluePort Label)) (hne : p ≠ root) :
    raw root tile p = none := by
  simp [raw, Configuration.place, hne]

/-- A singleton raw configuration is a nonempty connected assembly. -/
theorem raw_isAssembly (root : Geometry.Position d)
    (tile : TileType d (GluePort Label)) :
    IsAssembly (raw root tile) := by
  rw [IsAssembly, raw_support]
  constructor
  · exact Set.singleton_nonempty root
  · intro p hp q hq
    simp only [Set.mem_singleton_iff] at hp hq
    subst p
    subst q
    exact Relation.ReflTransGen.refl

/-- A singleton is binding-connected for every interaction law. -/
theorem raw_bindingConnected (law : Model.InteractionLaw (GluePort Label))
    (root : Geometry.Position d) (tile : TileType d (GluePort Label)) :
    BindingConnected law (raw root tile) := by
  rw [BindingConnected, raw_support]
  intro p hp q hq
  simp only [Set.mem_singleton_iff] at hp hq
  subst p
  subst q
  exact Relation.ReflTransGen.refl

variable [DecidableEq Label]

end SingletonRoot

end System

end ATAM

end Tile


