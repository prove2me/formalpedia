-- Prove2me | Definitions.hex_34.hex_de.Def_Tile_Construction_Prefix_PrefixeTypedOwned_grp
-- name    : Tile_Construction_Prefix_PrefixeTypedOwned_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T17:52:45.948019+00:00
-- url     : https://prove2.me/theorems/34de2eaf-4266-5b0a-84e4-72435688ce0c
-- title:
--   Prefix.PrefixeTypedOwned and 8 more modules
-- statement:
--   Definition layer of 9 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Prefix.PrefixeTypedFamily`, `Tile.Construction.Prefix.EvenStitchRoles`, `Tile.Construction.Prefix.ProbeTailRouteChainReceiver`, `Tile.Construction.Prefix.DoubleComposition`, `Tile.Construction.Prefix.EvenStitchContact`, `Tile.Construction.Prefix.EvenTailReceivers`, `Tile.Construction.Prefix.DoubleSchedule`, `Tile.Construction.Prefix.StationContact`, `Tile.Construction.Prefix.PrefixeTypedOwned`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/PrefixeTypedFamily.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenStitchRoles.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ProbeTailRouteChainReceiver.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/DoubleComposition.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenStitchContact.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenTailReceivers.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/DoubleSchedule.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/StationContact.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/PrefixeTypedOwned.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_b8.hex_f2.Def_Tile_Construction_Prefix_StoreExit
import Definitions.hex_e1.hex_01.Def_Tile_Construction_Prefix_DoubleScheduleCore
import Definitions.hex_f3.hex_68.Def_Tile_Construction_Prefix_StationRoute_part2

-- source: Tile.Construction.Prefix.PrefixeTypedFamily
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- **The typed Q6E family of frame `j`**: the frozen frame of the typed source union. -/
def q6eTyped (j : Fin 4) : Tile.Construction.Family.Family String :=
  Tile.Construction.Frames.Frozen.family j Tile.Construction.Prefix.Lo3PrefixEven.sourceBase

end Tile.Construction.Prefix.PrefixeTypedFamily



end

-- source: Tile.Construction.Prefix.EvenStitchRoles
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.EvenStitchRoles

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W Tag tag)

open Tile.Construction.Prefix.ProbeTailRouteChainTyped (TW inF inW outs)

open Tile.Construction.Prefix.EvenWire (spellE spellTileE toChain cap14 preE restE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

abbrev Role := Tile.Construction.Prefix.Stitch.StitchRole

/-- The framed stitch role. -/
def frameRole (turn : Fin 4) (r : Role) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile turn (Tile.Construction.Prefix.Stitch.faces r)

open Tile.Construction.Prefix.SealLN (Phase serialTile firstPort finalPort)

def capRetained15 : Bool := decide (0 < (Tile.Construction.Prefix.SealLN.points .cap).length - 15)

theorem capRetained15_true : capRetained15 = true := by decide

/-- The first retained cap role of the even seal (source cap cell 15). -/
def evenCap0 : Tile.Construction.Prefix.Lo3PrefixEven.SealRole := .cap
    ⟨0, of_decide_eq_true capRetained15_true⟩

/-- Its physical tile. -/
abbrev evenCapTile : PhysicalTile 3 String := Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.gen
    evenCap0

end Tile.Construction.Prefix.EvenStitchRoles



end

-- source: Tile.Construction.Prefix.ProbeTailRouteChainReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRouteChainReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailRoutePt (UnitStep)

open Tile.Construction.Prefix.ProbeTailRouteChainWire

open Tile.Construction.Prefix.ProbeTailRouteChainTyped

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

abbrev TileS := PhysicalTile 3 String

abbrev Role := Tile.Construction.Passes.Lift.ChainStock.Role

/-- A receiver node is either one of the three CHAIN-family roles or the
actual initial PROBE LU appended to that stock. -/
inductive Node where
  | role (r : Role)
  | exit
  deriving DecidableEq

/-- The actual source PROBE LU which receives the seal launch wire. -/
def exitTileT : TileS := Tile.Construction.Probe.Lu.sourceLu false .head false

/-- The physical tile of a receiver node. -/
def nodeTile : Node → TileS
  | .role r => Tile.Construction.Passes.Lift.ChainStock.faces r
  | .exit => exitTileT

/-- Input face of a receiver node. -/
def nodeInF : Node → Direction 3
  | .role r => inF r
  | .exit => zm

/-- Input wire of a receiver node. -/
def nodeInW : Node → W
  | .role r => inW r
  | .exit => .launch

/-- Exactly the source image of the working-reset, return and seal roles. -/
def chainStock : Finset TileS :=
  (Finset.univ : Finset Role).image Tile.Construction.Passes.Lift.ChainStock.faces

/-- The corrected stock for the complete route. -/
def chainExitStock : Finset TileS := insert exitTileT chainStock

theorem reset_length_pos (p : ResetPhase) : 0 < (points p).length := by
  cases p <;> exact Nat.succ_pos _

theorem seal_length_pos (p : Tile.Construction.Prefix.SealLN.Phase) :
    0 < (Tile.Construction.Prefix.SealLN.points p).length := by
  cases p <;> exact Nat.succ_pos _

def resetSerialNode (p : ResetPhase) (i : Fin (points p).length) : Node :=
  .role (.inl (.inl ⟨p, i⟩))

def resetForkNode (b : Bool) : Node := .role (.inl (.inr b))

def returnNode (r : Tile.Construction.Prefix.Return.Role) : Node := .role (.inr (.inl r))

def sealNode (r : Tile.Construction.Prefix.SealLN.Role) : Node := .role (.inr (.inr r))

/-- The receiving node named by a typed CHAIN wire.  This is semantic pattern
matching, not parsing a String and not scanning a stock. -/
def recv : W → Option Node
  | .rEdge p k =>
      if h : k + 1 < (points p).length then
        some (resetSerialNode p ⟨k + 1, h⟩)
      else none
  | .rLower true =>
      some (resetSerialNode .lowerFirst ⟨0, reset_length_pos .lowerFirst⟩)
  | .rLower false =>
      some (resetSerialNode .lowerMiddle ⟨0, reset_length_pos .lowerMiddle⟩)
  | .rWestIn => some (resetSerialNode .west ⟨0, reset_length_pos .west⟩)
  | .rUpper => some (resetSerialNode .head ⟨0, reset_length_pos .head⟩)
  | .rTailFork => some (resetForkNode true)
  | .rArrive => some (resetForkNode false)
  | .resetEntry => some (resetSerialNode .tail ⟨0, reset_length_pos .tail⟩)
  | .fromHead => some (returnNode (.entrance ⟨0, by decide⟩))
  | .toQ0 => some (sealNode (.cap ⟨0, by decide⟩))
  | .retE i =>
      if h : 0 < i ∧ i < 35 then some (returnNode (.entrance ⟨i, h.2⟩))
      else none
  | .retM i =>
      if h : 0 < i ∧ i < 35 then some (returnNode (.middle ⟨i, h.2⟩))
      else none
  | .retT i =>
      if h : 0 < i ∧ i < 36 then some (returnNode (.terminal ⟨i, h.2⟩))
      else none
  | .retFork => some (returnNode .fork)
  | .retCont => some (returnNode (.middle ⟨0, by decide⟩))
  | .retStop => some (returnNode (.terminal ⟨0, by decide⟩))
  | .sEdge .cap i =>
      if h : 14 ≤ i ∧ i + 1 < (Tile.Construction.Prefix.SealLN.points .cap).length then
        some (sealNode (.cap ⟨i + 1 - 14, by omega⟩))
      else none
  | .sEdge .west i =>
      if h : i + 1 < (Tile.Construction.Prefix.SealLN.points .west).length then
        some (sealNode (.west ⟨i + 1, h⟩))
      else none
  | .sEdge .head i =>
      if h : i + 1 < (Tile.Construction.Prefix.SealLN.points .head).length then
        some (sealNode (.head ⟨i + 1, h⟩))
      else none
  | .sFork => some (sealNode .fork)
  | .sCont => some (sealNode (.west ⟨0, seal_length_pos .west⟩))
  | .sStop => some (sealNode (.head ⟨0, seal_length_pos .head⟩))
  | .launch => some .exit

end Tile.Construction.Prefix.ProbeTailRouteChainReceiver



end

-- source: Tile.Construction.Prefix.EvenStitchContact
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.EvenStitchContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W Tag tag Incomparable)

open Tile.Construction.Prefix.ProbeTailRouteChainTyped (TW inF inW outs)

open Tile.Construction.Prefix.ProbeTailRouteChainReceiver (nodeInF)

open Tile.Construction.Prefix.EvenWire (spellE spellTileE toChain cap14 preE restE)

open Tile.Construction.Prefix.EvenStitchRoles (frameRole evenCapTile)

open Tile.Construction.Prefix.Return (xp zp zm)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

abbrev Role := Tile.Construction.Prefix.Stitch.StitchRole

/-- The designated input face of a stitch role. -/
def roleIn (r : Role) : Direction 3 :=
  match toChain r with
  | some c => inF c
  | none => xp

/-- A framed stitch role whose designated input is the given face. -/
def StitchChild (turn : Fin 4) (x : PhysicalTile 3 String) (d : Direction 3) : Prop :=
  ∃ r' : Role, x = frameRole turn r' ∧ turnJ turn (roleIn r') = d

/-- Reset and return wire tags (not the seal wires or the launch). -/
def isRR : Tag → Bool
  | .sEdge _ | .sFork | .sCont | .sStop | .launch => false
  | _ => true

end Tile.Construction.Prefix.EvenStitchContact



end

-- source: Tile.Construction.Prefix.EvenTailReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.Spelling (labelSpell)

open Tile.Construction.Prefix.EvenStoreStart (evenEdgeChars)

end Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (axisSegment polyline guideTile thisPoint)

open Tile.Construction.Prefix.PathGeometry Tile.Construction.Prefix.PolylineAdjacency

def sourceSegments : List (Pt × Pt) :=
  Tile.Construction.Prefix.EvenStation.corners.zip Tile.Construction.Prefix.EvenStation.corners.tail

def segments : List (Pt × Pt) :=
  [(((7,1,1) : Pt),((7,1,0) : Pt))] ++ sourceSegments ++
    [(((8,1,-1) : Pt),((8,1,0) : Pt))]

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

def point (i : Fin detour.length) : Pt := detour[i.val]

def position (i : Fin detour.length) : Position 3 :=
  pos (point i).1 (point i).2.1 (point i).2.2

def previous (i : Fin detour.length) : Pt :=
  if i.val = 0 then (7,1,0) else detour[i.val-1]'(by omega)

def incoming (i : Fin detour.length) : Direction 3 := toward (point i) (previous i)

def outgoing (i : Fin detour.length) : Direction 3 :=
  if h : i.val+1 < detour.length then toward (point i) (detour[i.val+1]'h) else zp

def inputLabel (i : Fin detour.length) : String :=
  if i.val=0 then backwriteIn else backwriteEdge (i.val-1)

def outputLabel (i : Fin detour.length) : String :=
  if i.val+1 < detour.length then backwriteEdge i.val else backwriteResume

def move (i : Fin detour.length) : PhysicalMove 3 String := (position i,detourTile i)

def tile2 (d₁ : Direction 3) (g₁ : String)
    (d₂ : Direction 3) (g₂ : String) : PhysicalTile 3 String := fun e =>
  if e = d₁ then some g₁ else if e = d₂ then some g₂ else none

def guideFirst (s : State) (b : Bool) : PhysicalMove 3 String :=
  (pos 8 1 0, spellTile (Tile.Construction.Prefix.Station.firstGuideTile false s b
    (pos 8 1 0) (guideTile false (step s b).2 0)))

end Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Detour

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation

open Tile.Construction.Prefix.EvenRoute

open NativeGeometry.Detour

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

end Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Guide Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.NativeReturn (toward)

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

def position (i : Fin 63) : Position 3 :=
  pos (thisPoint i).1 (thisPoint i).2.1 (thisPoint i).2.2

def output (i : Fin 63) : Direction 3 := toward (thisPoint i) (nextPoint i)

def input (s : State) (b : Bool) (i : Fin 63) : Direction 3 :=
  if i.val = 0 ∧ (hasTail s || isTrigger s b) = true then zm
  else toward (thisPoint i) (prevPoint i)

def inputPort (s : State) (b : Bool) (i : Fin 63) : Label :=
  if i.val = 0 ∧ hasTail s = false ∧ isTrigger s b = true then .backwriteResume
  else .guide false (step s b).2 (incoming i)

def query (s : State) (b : Bool) (i : Fin 63) : Label :=
  .guide false (step s b).2 (outgoing i)

def tile (s : State) (b : Bool) (i : Fin 63) : PhysicalTile 3 Label :=
  firstGuideTile false s b (position i) (guideTile false (step s b).2 i)

def move (s : State) (b : Bool) (i : Fin 63) : PhysicalMove 3 String :=
  (position i, spellTile (tile s b i))

def nextTile (s : State) (b : Bool) (i : Fin 63) : PhysicalTile 3 Label :=
  if h : i.val + 1 < 63 then tile s b ⟨i.val + 1, h⟩ else forkTile false s b

def nextPosition (i : Fin 63) : Position 3 :=
  if h : i.val + 1 < 63 then position ⟨i.val + 1, h⟩ else pos 31 1 0

end Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.EvenRoute

def predecessorPosition (s : State) (b : Bool) : Position 3 :=
  if hasTail s || isTrigger s b then pos 8 1 (-1) else pos 7 1 0

attribute [local irreducible]
  Tile.Construction.Prefix.EvenRoute.cell Tile.Construction.Prefix.EvenRoute.segStart
  Tile.Construction.Prefix.EvenRoute.outDir
  Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide.position

attribute [local irreducible] Tile.Construction.Prefix.EvenRoute.inDir
  Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide.move

end Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Guide

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.EvenStation (reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide

/-- Only guide interior/fork ports and the private resumed input. -/
def key : Label → Option Unit
  | .guide false _ (.edge _) => some ()
  | .guide false _ .fork => some ()
  | .backwriteResume => some ()
  | _ => none

def NoKey (t : PhysicalTile 3 Label) : Prop := ∀ d, (t d).bind key = none

end Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Guide

namespace Tile.Construction.Prefix.EvenTailReceivers.Guide

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide

open Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Guide

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

end Tile.Construction.Prefix.EvenTailReceivers.Guide

namespace Tile.Construction.Prefix.EvenTailReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Family.OwnedFrame (turnJ)

open NativeGeometry.Guide

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

end Tile.Construction.Prefix.EvenTailReceivers

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation Tile.Construction.Prefix.EvenRoute

open NativeGeometry.Detour

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

end Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour

namespace Tile.Construction.Prefix.EvenTailReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation Tile.Construction.Prefix.EvenRoute

open NativeGeometry.Detour

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

end Tile.Construction.Prefix.EvenTailReceivers

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Fork

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Guide Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.EvenStation (reader spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep)

/-- The two fork output queries are excluded only at their receiving faces. -/
def Safe (d : Direction 3) : Label → Prop
  | .north (.lo false _ 3) => d ≠ zm
  | .resetStart false _ => d ≠ ym
  | _ => True

def Clear (t : PhysicalTile 3 Label) : Prop :=
  ∀ d l, t d = some l → Safe d l

def Clean (t : PhysicalTile 3 String) : Prop :=
  (∀ q : State, t zm ≠ some (evenSpell (.north (.lo false q 3)))) ∧
  (∀ k : ResetKey, t ym ≠ some (evenSpell (.resetStart false k)))

end Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Fork

namespace Tile.Construction.Prefix.EvenTailReceivers.Fork

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Station (forkTile resetKey)

open Tile.Construction.Prefix.EvenStation (reader spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep)

open Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Fork

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

def tile (s : State) (b : Bool) : PhysicalTile 3 String :=
  spellTile (forkTile false s b)

def nextTile (s : State) (b : Bool) : PhysicalTile 3 String :=
  spellTile (reader (step s b).2 false .lu)

def firstReset : Tile.Construction.Prefix.Stitch.StitchRole :=
  .workingReset .tail
      ⟨0,Tile.Construction.Prefix.ProbeTailRouteChainReceiver.reset_length_pos .tail⟩

end Tile.Construction.Prefix.EvenTailReceivers.Fork

namespace Tile.Construction.Prefix.EvenTailReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

end Tile.Construction.Prefix.EvenTailReceivers

namespace Tile.Construction.Prefix.EvenTailReceivers.Handoff

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

end Tile.Construction.Prefix.EvenTailReceivers.Handoff



end

-- source: Tile.Construction.Prefix.StationContact
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StationRoute

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositPrefixForeign

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

noncomputable section

/-- The framed spelled image of a typed station role. -/
def frameTile (turn : Fin 4) (u : PhysicalTile 3 Label) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile turn (physicalSpell u)

abbrev tri (s : State) (b : Bool) : State × Bool × List Bool := (s, b, [])

/-- A framed odd station role of some state, read bit and occurrence, with
its designated input direction. -/
def StationChild (turn : Fin 4) (x : PhysicalTile 3 String) (d : Direction 3) : Prop :=
  ∃ (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length),
    x = frameTile turn ((route s b)[k]).2 ∧ turnJ turn (inDir s b k) = d

end

end Tile.Construction.Prefix.StationContact



end

-- source: Tile.Construction.Prefix.PrefixeTypedOwned
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedOwned

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedFrameZero

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Prefix.PrefixeTypedFamily

open Tile.Construction.Prefix.State (State)

/-- **The catalogue repoint of frame `j`**: the v7g family `.q6e j` is the typed family. -/
def Repoint (j : Fin 4) : Prop := Inv.family (.q6e j) = q6eTyped j

variable {La : Type} [DecidableEq La]

end Tile.Construction.Prefix.PrefixeTypedOwned



end


