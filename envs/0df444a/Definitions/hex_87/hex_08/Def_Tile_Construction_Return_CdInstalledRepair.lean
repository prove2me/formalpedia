-- Prove2me | Definitions.hex_87.hex_08.Def_Tile_Construction_Return_CdInstalledRepair
-- name    : Tile_Construction_Return_CdInstalledRepair
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:24:52.929673+00:00
-- url     : https://prove2.me/theorems/870843ca-38a7-5074-bb95-d55448a739a6
-- title:
--   Tile.Construction.Return.CdInstalledRepair
-- statement:
--   # 1. The new override; the old definition is not changed. -/.
--
--   Definition layer of module `Tile.Construction.Return.CdInstalledRepair` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/CdInstalledRepair.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_15.hex_c2.Def_Tile_Construction_Family_FChainLft_grp
import Definitions.hex_5e.hex_18.Def_Tile_Construction_Return_CdCoherence

set_option autoImplicit false

namespace Tile.Construction.Return.CdInstalledRepair

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.CDprime (Port Role sourceFaces xp xm yp ym zp zm)

open Tile.Construction.Labels.Inventory (r5Inventory)

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn startT)

open Tile.Construction.Return.RetNativeJ (fN sideImg sideName rotD)

open Tile.Construction.Return.RetResidue (fS)

open Tile.Construction.Return.CdNativeJ (RT tileOf konnTile gateTile refSys refStock)

open Tile.Construction.Return.CdCoherence (portName spellCD)

open Tile.Construction.Family.AlphabetPresenter (ZStem)

abbrev RawTile := Tile.Construction.Return.Generated.PhysicalTile

noncomputable section

def row299 : Fin 305 := 299

def konnCarrier (s : Fin 4) : PhysicalTile 3 String :=
  fN 2 s (inventoryTileAt row299.val)

open Classical in
def fCS' (s : Fin 4)
    (g : PhysicalTile 3 Port → PhysicalTile 3 String)
    (t : PhysicalTile 3 Port) : PhysicalTile 3 String :=
  if t = konnTile then konnCarrier s else Tile.Construction.Family.GateFibre3.fCS s g t

/-- **Carried table fact (RET_START shapes).**  Every RET_START row has a blank `+x` face or
a nonblank `−x` face (C0 has the opposite combination).  Checking it means reading the 92 rows of
the generated `startT`, so it is a named table fact, not proved here. -/
def StartShape : Prop :=
  ∀ e ∈ startT, inventoryTileAt e.row xp = none ∨
    (inventoryTileAt e.row xm).isSome = true

section StartSearch

attribute [local irreducible] Tile.Construction.Return.Generated.startT

end StartSearch

inductive Wire where
  | cd (p : Port)
  | bstop
  deriving DecidableEq, Fintype

def portBody : Port → String
  | .konn => "konn"
  | .cEdge i => "('C',)," ++ toString i.val
  | .dEntry => "D,entry"
  | .dCont => "D,cont"
  | .dStop => "D,stop"
  | .contEdge i => "('Dcont',)," ++ toString i.val
  | .dGate => "D,gate"

def wireBody : Wire → String
  | .cd p => portBody p
  | .bstop => "('Bstop',),27"

def rawName (w : Wire) : String :=
  Tile.Construction.Return.Source.SourceLabel.spell (.retWire (wireBody w))

def baseName (w : Wire) : String :=
  "c43-r1-ret[" ++ wireBody w ++ "]"

def zeroName (w : Wire) : String := baseName w ++ "#side0"

def wireName (s : Fin 4) (w : Wire) : String :=
  baseName w ++ "#side" ++ toString s.val

def repairText (a : String) : String :=
  Tile.Construction.Return.SourceDecomposition.stripDriver a ++ "#side0"

section TextCertificates

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

end TextCertificates

def spellWire (frame s : Fin 4) (t : PhysicalTile 3 Wire) :
    PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile frame (fun d =>
    (t ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
        s.val)).symm d)).map (wireName s))

/-- Source path order, not a search or enumeration of a physical stock. -/
def cRow : Fin 13 → Fin 305 :=
  ![164, 102, 103, 104, 105, 66, 106, 107, 67, 159, 213, 158, 212]

def dRow : Fin 35 → Fin 305 :=
  ![214, 225, 236, 239, 240, 241, 242, 243, 244, 245,
    215, 216, 217, 218, 219, 220, 221, 222, 223, 224,
    226, 227, 228, 229, 230, 231, 232, 233, 234, 235,
    237, 160, 108, 238, 161]

def roleRow : Role → Fin 305
  | .c i => cRow i
  | .fork => 143
  | .cont i => dRow i
  | .stop => 142

def roleWire (r : Role) : PhysicalTile 3 Wire :=
  GlueLift.liftTile Wire.cd (sourceFaces r)

def konnSource : PhysicalTile 3 Wire := fun d =>
  if d = xm then some (.cd .konn)
  else if d = zm then some .bstop else none

def cdLabel (s : Fin 4) (p : Port) : String :=
  Tile.Construction.Frames.Frozen.label 2 (portName s p)

def wireLabel (s : Fin 4) (w : Wire) : String :=
  Tile.Construction.Frames.Frozen.label 2 (wireName s w)

def gateLaunch (s : Fin 4) : String :=
  Tile.Construction.Frames.Frozen.label (Tile.Construction.Frames.FrozenBgateSides.totalFrame s 2)
    (Tile.Construction.Frames.FrozenBgate.bfLaunch
        (Tile.Construction.Frames.FrozenBgateSides.totalFrame s 2))

end

end Tile.Construction.Return.CdInstalledRepair


