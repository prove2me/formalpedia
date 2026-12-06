-- Prove2me | Definitions.hex_85.hex_26.Def_Tile_Construction_Orientation_Origin
-- name    : Tile_Construction_Orientation_Origin
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:38:34.231506+00:00
-- url     : https://prove2.me/theorems/85268bfb-07a1-54a3-80e5-f259289b3784
-- title:
--   Tile.Construction.Orientation.Origin
-- statement:
--   Orientation cone, ORIGIN.
--
--   Definition layer of module `Tile.Construction.Orientation.Origin` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/Origin.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_39.hex_2f.Def_Tile_Construction_Origin_Contact

set_option autoImplicit false

namespace Tile.Construction.Orientation.Origin

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (TileRow blankRow xm xp ym yp zm zp)

open Tile.Construction.Family.OriginE (rotate tag frameLabel seal0 gateTile)

open Tile.Construction.Origin.Codebook (E dp rcRows rcDecode cS cG)

open Tile.Construction.Origin.Orient (rowAt)

open Tile.Construction.Origin.Contact (rowOK inp rowCount)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.E
    Tile.Construction.Passes.Delay.DepositRepairStock.N starInventory

attribute [local irreducible] Tile.Construction.Family.OriginERetCDData.nativeKeys

/-- The face permutation of frame `j`: native face `q` appears at `σ j q`. -/
abbrev σ (j : Fin 4) : Equiv.Perm (Direction 3) :=
    Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)

/-- The ORIGIN tag namespace. -/
abbrev WNs (l : String) : Prop := Tile.Construction.Origin.Ns.WNs l

/-- The native (frame `0`, untagged) tile of row `n`. -/
def nt (n : Nat) : PhysicalTile 3 String := fun q => dp ((rowAt n).code q)

/-- Row `n` of frame `j`. -/
def rowTile (j : Fin 4) (n : Nat) : PhysicalTile 3 String := rotate j (GlueLift.liftTile tag (nt n))

/-- The seal's Q6SEAL input label. -/
abbrev sealIn : String := "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,head,5]]"

/-- The gate's input face in frame `j`: its ORIGIN-tagged face (`gateTile` is a literal key,
already turned). -/
def gateIn : Fin 4 → Direction 3
  | ⟨0, _⟩ => yp
  | ⟨1, _⟩ => xp
  | ⟨2, _⟩ => ym
  | ⟨3, _⟩ => xm

/-- The gate faces: the tagged face is the input, the other face is outside the namespace. -/
def gateOK (j : Fin 4) (d : Direction 3) : Bool :=
  match gateTile j d with
  | none => true
  | some l => if d = gateIn j then l == frameLabel j (tag (E cG)) else l.toList[0]? != some 'W'

/-- The block sources: the ORIGIN rows and the seal of every frame, with a U* tile. -/
inductive Src where
  | row (j : Fin 4) (n : Nat) (hn : n < rowCount) (hmem : rowTile j n ∈ starInventory.stock)
  | seal (j : Fin 4) (hmem : rotate j seal0 ∈ starInventory.stock)

/-- The physical tile of a source. -/
def tileRaw : Src → PhysicalTile 3 String
  | .row j n _ _ => rowTile j n
  | .seal j _ => rotate j seal0

/-- The designated input face of a source. -/
def input : Src → Direction 3
  | .row j n _ _ => σ j (inp (rowAt n))
  | .seal j _ => σ j ym

/-- The child outside the block: the ORIGIN gate of frame `j` on its input. -/
def GateChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ j : Fin 4, u = gateTile j ∧ e.opposite = gateIn j

/-- The `ConeLaw` clause of one source, with the gate child. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨ GateChild u e

end

end Tile.Construction.Orientation.Origin


