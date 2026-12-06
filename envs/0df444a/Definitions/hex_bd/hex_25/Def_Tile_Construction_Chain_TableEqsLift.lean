-- Prove2me | Definitions.hex_bd.hex_25.Def_Tile_Construction_Chain_TableEqsLift
-- name    : Tile_Construction_Chain_TableEqsLift
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T16:11:43.640802+00:00
-- url     : https://prove2.me/theorems/bd25a108-ef83-5e01-b4c8-1af8bd54d8a9
-- title:
--   Tile.Construction.Chain.TableEqsLift
-- statement:
--   LIFT, TDN and OUT pieces are shears of one unsheared route (piece tables).
--
--   Definition layer of module `Tile.Construction.Chain.TableEqsLift` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/TableEqsLift.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_97.hex_83.Def_Tile_Construction_Chain_LiftOutBox

set_option autoImplicit false

namespace Tile.Construction.Chain.TableEqsLift

open Tile.Construction.Passes.Tdn.KTables (stationCells prefixCells segCells headCells)

open Tile.Construction.Chain.LiftOutBox (sx liftSt liftPre liftSegE liftSegW liftHead outPre outSegE outSegW outHead)

/-- A lattice cell `(x, y, z)`. -/
abbrev C := ℤ × ℤ × ℤ

/-- A list moved `d` along `x`. -/
def sxL (d : ℤ) (l : List C) : List C := l.map (sx d)

end Tile.Construction.Chain.TableEqsLift


