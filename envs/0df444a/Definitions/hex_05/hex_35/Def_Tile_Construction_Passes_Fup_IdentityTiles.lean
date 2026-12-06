-- Prove2me | Definitions.hex_05.hex_35.Def_Tile_Construction_Passes_Fup_IdentityTiles
-- name    : Tile_Construction_Passes_Fup_IdentityTiles
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:42:47.616314+00:00
-- url     : https://prove2.me/theorems/05356e07-f962-43b7-a7b7-b096202aa06e
-- title:
--   Tile.Construction.Passes.Fup.IdentityTiles
-- statement:
--   The FUP pass-`0` labels at the identity transition.
--
--   Definition layer of module `Tile.Construction.Passes.Fup.IdentityTiles` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/IdentityTiles.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_7c.hex_14.Def_Tile_Construction_Passes_Fup_TypedFamily

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.IdentityTiles

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lft1Control (step written)

open Tile.Construction.Passes.Lift.Lift1J (Parity LL tag' relabel stationL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tagR TR LoR WR HR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab stL rtL idS)

open Tile.Construction.Passes.Fup.TypedFamily (stationTiles routeTiles)

/-- The identity transition stays in `idS` on either read bit. -/
theorem step_idS (b : Bool) : step idS b = idS :=
  Tile.Construction.Passes.Lift.CopyFamily.identity_step b

/-- A station label of the context `(p, idS, b)`, its successor state named by the identity law. -/
def stationLab (p : Parity) (b : Bool) (l : LL) : FLab := .inl (tag' p idS b idS l)

/-- A route label of parity `p` (the route's `reset-start` is the station's `reset`). -/
def routeLab (p : Parity) (l : LR) : FLab :=
  if l = .resetStart then .inl (tag' p idS false idS .reset) else .inr (tagR p .D l)

theorem stL_eq (p : Parity) (b : Bool) : stL p b = stationLab p b := by
  funext l
  change Sum.inl (tag' p idS b (step idS b) l) = Sum.inl (tag' p idS b idS l)
  rw [step_idS]

/-- Station `b` of parity `p` (positions dropped), labelled by `stationLab`. -/
def idStationTiles (p : Parity) (b : Bool) : List (PhysicalTile 3 FLab) :=
  (stationL p b b).map fun m => relabel (stationLab p b) m.2

/-- The distinct route tiles of parity `p`, labelled by `routeLab`. -/
def idRouteTiles (p : Parity) : List (PhysicalTile 3 FLab) :=
  (TR ++ LoR true ++ WR ++ LoR false ++ HR).map fun m => relabel (routeLab p) m.2

theorem stationTiles_eq (p : Parity) (b : Bool) : stationTiles p b = idStationTiles p b := by
  unfold stationTiles idStationTiles
  rw [stL_eq]

/-- A label whose state is `idS`: a transition-private label `prv p idS b l`, or a state-scoped
label. -/
def IdState : FLab → Prop
  | .inl (.prv _ s _ _) => s = idS
  | _ => True

end Tile.Construction.Passes.Fup.IdentityTiles


