-- Prove2me | Definitions.hex_46.hex_01.Def_Tile_ATAM_TranslateForcedPrefix
-- name    : Tile_ATAM_TranslateForcedPrefix
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:40:08.921823+00:00
-- url     : https://prove2.me/theorems/4601295c-b0f1-40f2-a1fb-e6dd79e1a56f
-- title:
--   Tile.ATAM.TranslateForcedPrefix
-- statement:
--   Forced prefixes commute with lattice translation.
--
--   Definition layer of module `Tile.ATAM.TranslateForcedPrefix` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/TranslateForcedPrefix.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_41.hex_e2.Def_Tile_ATAM_ForcedPrefix
import Definitions.hex_e0.hex_76.Def_Tile_ATAM_TranslateRun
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

namespace Tile.ATAM

open Tile.Geometry

open Tile.ATAM.TranslationDynamics

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A legal attachment in a translated state is exactly the corresponding
attachment in the source state. -/
theorem System.canAttach_translate_iff
    (v : Position d) (S : System d Label) (before : S.State)
    (p : Position d) (tile : TileType d (GluePort Label)) :
    (translateSystem v S).CanAttach (translateState v S before)
        (Position.translate v p) tile ↔
      S.CanAttach before p tile := by
  simp only [System.CanAttach, translateSystem_tileSet,
    translateSystem_temperature, translateSystem_glue, translateState]
  exact and_congr Iff.rfl
    (enabledAt_translate_iff S.temperature S.glue.interactionLaw before.1 v p tile)

namespace ForcedPrefix

variable {S : System d Label} {N : ℕ}

/-- Translate every state and placement of a forced prefix.  Global
uniqueness is reflected through the inverse lattice translation. -/
def translate (v : Position d) (P : ForcedPrefix S N) :
    ForcedPrefix (translateSystem v S) N where
  state i := translateState v S (P.state i)
  pos i := Position.translate v (P.pos i)
  tile i := P.tile i
  legal i := System.canAttach_translateState v S (P.legal i)
  next i := by
    rw [← System.translateState_attachState v S (P.legal i)]
    exact congrArg (translateState v S) (P.next i)
  unique i p tile := by
    have hcan :
        (translateSystem v S).CanAttach
            (translateState v S (P.state i.castSucc)) p tile ↔
          S.CanAttach (P.state i.castSucc)
            (Position.translate (-v) p) tile := by
      simpa using System.canAttach_translate_iff v S
        (P.state i.castSucc) (Position.translate (-v) p) tile
    rw [hcan, P.unique i]
    constructor
    · rintro ⟨hp, ht⟩
      refine ⟨?_, ht⟩
      have := congrArg (Position.translate v) hp
      simpa using this
    · rintro ⟨hp, ht⟩
      refine ⟨?_, ht⟩
      rw [hp, Position.translate_neg]

end ForcedPrefix

end Tile.ATAM


