-- Prove2me | Definitions.hex_f3.hex_d9.Def_Tile_Construction_Family_OwnedBaseAtWalk
-- name    : Tile_Construction_Family_OwnedBaseAtWalk
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T06:50:37.828403+00:00
-- url     : https://prove2.me/theorems/f3d9a777-cbef-4e77-ad4d-a8c65ce2b6ce
-- title:
--   Tile.Construction.Family.OwnedBaseAtWalk
-- statement:
--   The Z10B source base: a label under an odd-Q6SER head contains no `@`.
--
--   Definition layer of module `Tile.Construction.Family.OwnedBaseAtWalk` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedBaseAtWalk.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedBaseAtWalk

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamOddHeads

/-- The fine odd-Q6SER heads, as the strings of the grammar heads
`Tile.Construction.Prefix.NorthStationHeads.oddHeadsL` (the same list as
`Tile.Construction.Family.OwnedFrameZero.oddHeads`,
`Tile.Construction.Family.OwnedBaseAt.walk_heads`). -/
def H : List String := Tile.Construction.Prefix.NorthStationHeads.oddHeadsL.map String.ofList

/-- The literal stems of the base labels that are outside the namespace of `H`. -/
def P : List String :=
  ["c43-word-",
   "DRP7_Q6SER_PRIVATE:",
   "c43-r1-DRP7:",
   "DRP7:",
   "c43-r1-B0:",
   "c43-r1-Q6SER-working-reset[",
   "c43-r1-Q6SER-periodic-return[",
   "c43-r1-Q6SER-direct-return[",
   "c43-r1-Q6SEAL-odd["]

/-- The string has no `@`. -/
def NoAt (x : String) : Prop := '@' ∉ x.toList

/-- **The weak base predicate**: a label under an odd-Q6SER head has no `@`. -/
def Ok (ℓ : String) : Prop := HeadIn H ℓ → NoAt ℓ

section Probe

open Tile.Construction.Prefix.State (bitsCode)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Passes.Lift.SpellChars

/-- The character list has no `@`. -/
def NA (a : List Char) : Prop := '@' ∉ a

end Probe

/-- Every face label of the family satisfies `Ok`. -/
abbrev FaceOk (F : Family String) : Prop := F.FaceLabelsIn (fun _ ℓ => Ok ℓ)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Tile.Construction.Family.OwnedBaseAtWalk


