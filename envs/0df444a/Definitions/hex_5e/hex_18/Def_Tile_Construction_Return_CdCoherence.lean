-- Prove2me | Definitions.hex_5e.hex_18.Def_Tile_Construction_Return_CdCoherence
-- name    : Tile_Construction_Return_CdCoherence
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T07:12:11.893312+00:00
-- url     : https://prove2.me/theorems/5e189316-91f1-4e6b-b9a6-c4fc15f6a9fc
-- title:
--   Tile.Construction.Return.CdCoherence
-- statement:
--   Frame coherence of RET's C′/D′ frame with the SELECT row, the C′ seam and the gate face.
--
--   Definition layer of module `Tile.Construction.Return.CdCoherence` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/CdCoherence.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_a1.hex_47.Def_Tile_Construction_Platform_Platform_grp
import Definitions.hex_de.hex_11.Def_Tile_Construction_Return_RetNativeJ

open Tile.Construction.Return.RetNativeJ (rotP rotD retFrame claimPos)

set_option autoImplicit false

namespace Tile.Construction.Return.CdCoherence

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.QT (rhoPow)

open Tile.ATAM.R5Service (Macro)

theorem comp_tie (frame s d : Fin 4) (h : (frame.val + s.val) % 4 = d.val) :
    Tile.Construction.Native.QT.comp (rhoPow frame.val) (rhoPow s.val) = rhoPow d.val := by
  revert h
  fin_cases frame <;> fin_cases s <;> fin_cases d <;>
    first | (intro _; rfl) | (intro h; exact absurd h (by decide))

/-- **The rotation tie**: RET's linear part is SELECT's quarter turn when
`frame + s ≡ d (mod 4)`. -/
theorem rotP_tie (frame s d : Fin 4) (h : (frame.val + s.val) % 4 = d.val) (p : Position 3) :
    rotP frame s p = (rhoPow d.val).rotatePosition p := by
  unfold rotP
  rw [← Tile.Construction.Native.QT.rotatePosition_comp, comp_tie frame s d h]

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

/-- The quarter turn of side `d` as an additive map. -/
def rotHom (d : Fin 4) : Position 3 →+ Position 3 :=
  AddMonoidHom.mk' (rhoPow d.val).rotatePosition (QuarterTurn.rotatePosition_add _)

theorem rot_z (d : Fin 4) : rotHom d ![0, 0, -14] = ![0, 0, -14] := by
  show (rhoPow d.val).rotatePosition _ = _
  cases rhoPow d.val <;> funext i <;> fin_cases i <;> rfl

section Spelling

open Tile.Construction.Labels.CDprime

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn)

/-- The side-tagged native name of a C′/D′ port (`"c43-r1-ret[…]#side<s>"`), built by `++`
only. -/
def portName (s : Fin 4) : Port → String
  | .konn => "c43-r1-ret[konn]#side" ++ toString s.val
  | .cEdge i => "c43-r1-ret[('C',)," ++ toString i.val ++ "]#side" ++ toString s.val
  | .dEntry => "c43-r1-ret[D,entry]#side" ++ toString s.val
  | .dCont => "c43-r1-ret[D,cont]#side" ++ toString s.val
  | .dStop => "c43-r1-ret[D,stop]#side" ++ toString s.val
  | .contEdge i => "c43-r1-ret[('Dcont',)," ++ toString i.val ++ "]#side" ++ toString s.val
  | .dGate => "c43-r1-ret[D,gate]#side" ++ toString s.val

/-- **The direct side-tagged spelling** of a structural C′/D′ tile: ports named by
`portName s`, faces turned by the side `s` then the frozen frame. -/
def spellCD (frame s : Fin 4) (t : PhysicalTile 3 Port) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile frame
    (fun d => (t ((Tile.Construction.Family.FrameAction.dirPerm (rhoPow s.val)).symm d)).map
        (portName s))

end Spelling

end Tile.Construction.Return.CdCoherence


