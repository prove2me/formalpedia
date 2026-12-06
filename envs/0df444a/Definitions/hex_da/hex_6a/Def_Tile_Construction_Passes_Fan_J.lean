-- Prove2me | Definitions.hex_da.hex_6a.Def_Tile_Construction_Passes_Fan_J
-- name    : Tile_Construction_Passes_Fan_J
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T21:32:57.850279+00:00
-- url     : https://prove2.me/theorems/da6a88e7-4f36-4578-a59c-9fda5dd2a01b
-- title:
--   Tile.Construction.Passes.Fan.J
-- statement:
--   The structural FAN in a joint system (J-form).
--
--   Definition layer of module `Tile.Construction.Passes.Fan.J` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/J.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_c4.hex_f3.Def_Tile_Construction_Passes_Fan_Receivers
import Definitions.hex_b0.hex_15.Def_Tile_Construction_Travel_Word_grp

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Probe.CrossBlock

open Tile.Construction.Travel.TdnJ (oneTileSystem)

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory (canonicalFanFamily)

noncomputable section

/-- Every glue of strength one. -/
def unitGlueS : GluePhysics Label := ⟨fun _ => 1⟩

/-- A tile of the structural FAN stock (the BF launcher). -/
def refTile : PhysicalTile 3 Label := bfLauncherTile false

theorem refTile_mem : refTile ∈ canonicalFanFamily.stock :=
  Tile.Construction.Family.Family.mem_stock.2 ⟨Sum.inr false, rfl⟩

/-- **The structural FAN reference system**: the structural FAN stock (`canonicalFanFamily`,
the family the native inventory installs spelled,
`Tile.Construction.Labels.PartialCatalog.lean:101`), every glue of strength one, temperature one,
one-tile seed (only receivers are used). -/
def refFanS : System 3 Label :=
  oneTileSystem unitGlueS canonicalFanFamily.stock refTile refTile_mem

variable {L' : Type} [DecidableEq L']

variable {f : PhysicalTile 3 Label → PhysicalTile 3 L'} {U : System 3 L'}
  {X : PhysicalTile 3 Label → Direction 3 → Prop}

end

end Tile.Construction.Passes.Fan.J


