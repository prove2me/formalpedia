-- Prove2me | Definitions.hex_ae.hex_16.Def_Tile_Construction_Intake_ReceiverCube_grp
-- name    : Tile_Construction_Intake_ReceiverCube_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:01:15.085461+00:00
-- url     : https://prove2.me/theorems/ae1695e5-67aa-58f9-9804-f66803f1fd2c
-- title:
--   Intake.ReceiverCube and 3 more modules
-- statement:
--   Definition layer of 4 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Intake.ApexChain`, `Tile.Construction.Intake.Chain`, `Tile.Construction.Intake.Parents`, `Tile.Construction.Intake.ReceiverCube`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/ApexChain.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/Chain.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/Parents.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/ReceiverCube.lean

import Definitions.hex_da.hex_b7.Def_Tile_Construction_Reset_ForwardChain
import Definitions.hex_3c.hex_3e.Def_Tile_Construction_Probe_ForwardChain
import Definitions.hex_10.hex_4d.Def_Tile_Construction_Invariant_RootOwnership
import Definitions.hex_22.hex_99.Def_Tile_Construction_Chain_TemplatesAll_part2_grp
import Definitions.hex_62.hex_10.Def_Tile_Construction_Prefix_ReceiverCentre_grp

-- source: Tile.Construction.Intake.ApexChain
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ApexChain

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Source

open Tile.Construction.Race.Race55Source (aIn aOut aInLabel aOutLabel nativeTile)

open Tile.Construction.Return.RetNativeJ (rotD rotP)

open Tile.Construction.Intake.TailConcrete (apexOff apexTile)

open Tile.Construction.Native.QT (rhoPow)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The APEX parity of `c`. -/
def par (c : ReceiverContext code) : Bool :=
  Tile.Construction.Prefix.ProbeTailDrivers.bitOf (Tile.Construction.Probe.RowFrame.rowParity
      c.height)

end

end Tile.Construction.Intake.ApexChain



end

-- source: Tile.Construction.Intake.Chain
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Chain

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The parent `a` lies on face `e` of the child `b`, with a positive bond in the
installed system (the relation of `IntakeParents`). -/
def Link (hcode : code.Valid) (hseed : code.seed.length = 1)
    (a b : Position 3 × TileType 3 (GluePort String)) : Prop :=
  ∃ e : Direction 3, Position.translate e.step b.1 = a.1 ∧
    0 < bondStrength (simulator code hcode hseed).glue.interactionLaw b.2 a.2 e

/-- The lane placement and frozen frame of a receiver context. -/
def frame (c : ReceiverContext code) (pl : (simulator code hcode hseed).Placement) :
    Position 3 × TileType 3 (GluePort String) :=
  (c.place pl.position,Tile.Construction.Frames.Frozen.tile c.turn pl.tile)

/-- Column origins of the structural chronology. -/
def colOrigin (k : ℕ) : Position 3 := Tile.Checker.TreeStock.pos (32*k) 0 0

end

end Tile.Construction.Intake.Chain



end

-- source: Tile.Construction.Intake.Parents
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ForwardBoundaries

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source Tile.Construction.Intake.Chain

open Tile.Construction.Chain.Render

open Tile.Construction.Chain.ProbeTailRouteChain (walkMovesT headA exitT)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Labels.Inventory.r5Inventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
  Tile.Construction.Platform.Construction.codeData

abbrev BMove := PhysicalMove 3 String

variable {code : CanonicalTargetCode 2}

def plainImage (c : ReceiverContext code) (a : BMove) : BMove :=
  (c.place a.1, Tile.Construction.Frames.Frozen.tile c.turn a.2)

def p5Image (c : ReceiverContext code) (a : BMove) : BMove :=
  (c.place a.1, Tile.Construction.Prefix.ProbeTailDrivers.renderS c.side a.2)

def chainStart (n : ℕ) : BMove :=
  (headA .P ((n : ℤ) + 2)).move

def q6Last (pre : List Bool) (bit : Bool) : BMove :=
  (Position.translate (colOrigin pre.length) (pos 31 1 0),
    Tile.Construction.Prefix.Spelling.physicalSpell
      (Tile.Construction.Prefix.Station.forkTile true (q6Run .head pre).2 bit))

end

end Tile.Construction.Intake.ForwardBoundaries

namespace Tile.Construction.Intake.Parents

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source Tile.Construction.Intake.Chain

open Tile.Construction.Prefix.ProbeState (State step)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

def probeFirst (c : ReceiverContext code) (k : Nat) : PhysicalMove 3 String :=
  (c.place (Position.translate
    (Position.translate (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds k)
      ((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side
          (Tile.Construction.Probe.RowFrame.rowParity k)).origin
        (Tile.Construction.Probe.RowFrame.probeTail c.fields.ds k).length))
    (Tile.Checker.TreeStock.pos (-1) 1 1)),
    Tile.Construction.Prefix.ProbeTailDrivers.luS c.side
        (Tile.Construction.Probe.RowFrame.rowParity k) .head)

def probeLast (c : ReceiverContext code) (k : Nat) : PhysicalMove 3 String :=
  Tile.Construction.Probe.ForwardChain.placedMove c (Tile.Construction.Probe.RowFrame.rowOffset c.C
      c.M c.fields.ds k)
    (Tile.Checker.TreeStock.pos 31 1 0,
      Tile.Construction.Prefix.ProbeStation.forkTile
          (Tile.Construction.Prefix.ProbeTailDrivers.bitOf
          (Tile.Construction.Probe.RowFrame.rowParity k))
        (Tile.Construction.Probe.ForwardChain.lastPair .head true (c.probeWord k).tail).1
        (Tile.Construction.Probe.ForwardChain.lastPair .head true (c.probeWord k).tail).2)

def resetFirst (c : ReceiverContext code) (k : Nat) : PhysicalMove 3 String :=
  Tile.Construction.Reset.ForwardChain.placedSourceMove c
      (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds k)
    (Tile.Construction.Reset.TailHead.tailSourceMove (Tile.Construction.Probe.RowFrame.rowParity k)
        0)

def resetLast (c : ReceiverContext code) (k : Nat) : PhysicalMove 3 String :=
  Tile.Construction.Reset.ForwardChain.placedSourceMove c (Position.translate
    (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds k)
    (Tile.Construction.Chain.Chain.cellPos (Tile.Construction.Chain.Chain.col
      (-((Tile.Construction.Probe.RowFrame.probeTail c.fields.ds k).length : Int)))))
    (Tile.Construction.Reset.TailHead.headSourceMove (Tile.Construction.Probe.RowFrame.rowParity k)
        (Fin.last 50))

theorem context_probe_eq (c : ReceiverContext code) (row : Fin (c.height + 1)) :
    c.probeMoves hcode hseed row =
      ((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side
          (Tile.Construction.Probe.RowFrame.rowParity row.val)).passSchedule
        (simulator code hcode hseed) .head (c.probeWord row.val)).map
          (Tile.Construction.Probe.ForwardChain.placedPlacement c
            (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val)) := by
  unfold ReceiverContext.probeMoves Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS
  rw [Tile.Construction.Reset.ForwardChain.offset_passSchedule (S := simulator code hcode hseed)
    (Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side
        (Tile.Construction.Probe.RowFrame.rowParity row.val))
    (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val) .head
        (c.probeWord row.val), List.map_map]
  rfl

theorem context_probe_head (c : ReceiverContext code) (row : Fin (c.height + 1)) :
    (c.probeMoves hcode hseed row).head? = some (probeFirst c row.val) := by
  rw [context_probe_eq]
  have he : c.probeWord row.val = true :: Tile.Construction.Probe.RowFrame.probeTail c.fields.ds
      row.val := rfl
  rw [he, Tile.Construction.Probe.ForwardChain.probe_pass_head]
  rfl

def apexTail (c : ReceiverContext code) : List (PhysicalMove 3 String) :=
  ((List.finRange 55).map (fun i =>
    (ReceiverRole.apex i : ReceiverRole hcode hseed c).move)) ++
      [(ReceiverRole.claim : ReceiverRole hcode hseed c).move]

def rowBlock (c : ReceiverContext code) (row : Fin (c.height + 1)) :
    List (PhysicalMove 3 String) :=
  c.probeMoves hcode hseed row ++
    if hr : row.val < c.height then c.resetMoves hcode hseed ⟨row.val, hr⟩ else []

end

end Tile.Construction.Intake.Parents



end

-- source: Tile.Construction.Intake.ReceiverCube
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ReceiverCube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

/-- The decoder centre cell displaced by `v` is the centred point
`(v₀, v₁, v₂-14)` of the same block. -/
theorem translate_centre_eq_at (n : ℕ) (q v : Position 3) :
    Position.translate v (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale n) q
        (Tile.Construction.Model.Repr.centerOff n)) =
      Tile.Construction.Chain.RetentionCommit.at_ n q (v 0, v 1, v 2 - 14) := by
  have hH := Tile.Construction.Chain.RetentionCommit.half_ge n
  have hb : Tile.Construction.Select.Sites.Bounded n
      (Tile.Construction.Race.Generated.pos 0 0 (-14)) := by
    intro i
    fin_cases i <;> simp [Tile.Construction.Race.Generated.pos] <;> omega
  funext k
  rw [Tile.Construction.Invariant.RootOwnership.centerOff_eq]
  simp only [Position.translate, Pi.add_apply, Blocks.cellOf,
      Tile.Construction.Chain.RetentionCommit.at_]
  rw [Tile.Construction.Select.Sites.blockOff_coe_of_bounded hb k]
  fin_cases k <;> simp [Tile.Construction.Race.Generated.pos,
                      Tile.Construction.Chain.RetentionHome.vec] <;> ring

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The receiver's decoder centre is the prime layout centre of its block. -/
theorem context_centre (context : ReceiverContext code) :
    context.centre hcode hseed =
      Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
            (Tile.Construction.Model.Repr.centerOff code.tiles.length) :=
  Tile.Construction.Prefix.ReceiverCentre.context_centre context

theorem receiverC_eq (n : ℕ) : receiverC n = Tile.Construction.Model.PayloadScale.r5C n := by
    unfold receiverC; rfl

theorem receiverM_eq (n : ℕ) : receiverM n = Tile.Construction.Model.PayloadScale.r5M n := by
    unfold receiverM; rfl

theorem receiverHeight_eq (n : ℕ) : receiverHeight n =
    Tile.Construction.Model.Scale.heightR5 n := by
  unfold receiverHeight; rfl

theorem receiverProbe_eq (n : ℕ) : receiverProbe n =
    Tile.Construction.Seed.MacroSeedWord.seedProbe n := by
  unfold receiverProbe; rfl

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Model.ServiceInstallLayout (incoming opp gX gY rotSide)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

/-- The receiver's decoder centre as a centred point of its block. -/
theorem context_centre_at (context : ReceiverContext code) :
    context.centre hcode hseed =
      at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
          (0, 0, -14) := by
  have h := translate_centre_eq_at code.tiles.length
    (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver) 0
  simp only [Position.translate, zero_add, Pi.zero_apply, zero_sub] at h
  rw [context_centre, h]

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

end Q6

end

end Tile.Construction.Intake.ReceiverCube



end


