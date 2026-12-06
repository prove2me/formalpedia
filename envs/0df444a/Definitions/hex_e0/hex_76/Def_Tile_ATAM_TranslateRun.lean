-- Prove2me | Definitions.hex_e0.hex_76.Def_Tile_ATAM_TranslateRun
-- name    : Tile_ATAM_TranslateRun
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:36:25.712532+00:00
-- url     : https://prove2.me/theorems/e0763021-6865-4aa7-8ceb-2146cd521385
-- title:
--   Tile.ATAM.TranslateRun
-- statement:
--   A chronology moves with its assembly.
--
--   Definition layer of module `Tile.ATAM.TranslateRun` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/TranslateRun.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_ca.hex_d6.Def_Tile_ATAM_TranslationDynamics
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

open Tile.Geometry

open Tile.ATAM.TranslationDynamics

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- **A legal attachment moves.** -/
theorem canAttach_translateState (v : Position d) (S : System d Label)
    {before : S.State} {p : Position d}
    {tile : TileType d (GluePort Label)} (h : S.CanAttach before p tile) :
    (translateSystem v S).CanAttach (translateState v S before)
      (Position.translate v p) tile :=
  ⟨h.1, (enabledAt_translate_iff S.temperature S.glue.interactionLaw before.1 v p
    tile).mpr h.2⟩

/-- **Translating commutes with attaching.** -/
theorem translateState_attachState (v : Position d) (S : System d Label)
    {before : S.State} {p : Position d}
    {tile : TileType d (GluePort Label)} (h : S.CanAttach before p tile) :
    translateState v S (S.attachState before p tile h)
      = (translateSystem v S).attachState (translateState v S before)
          (Position.translate v p) tile (canAttach_translateState v S h) := by
  apply Subtype.ext
  show ((S.attachState before p tile h).1).translate v
    = ((translateSystem v S).attachState (translateState v S before)
        (Position.translate v p) tile (canAttach_translateState v S h)).1
  rw [S.attachState_val, (translateSystem v S).attachState_val]
  exact Configuration.translate_place v before.1 p tile

namespace PlacementRun

variable {S : System d Label}

end PlacementRun

end System

end ATAM

end Tile

namespace Tile.ATAM.System

end Tile.ATAM.System


