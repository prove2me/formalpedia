-- Prove2me | Definitions.hex_c7.hex_85.Def_Tile_Construction_Intake_DeliveryOwnReceiverApart
-- name    : Tile_Construction_Intake_DeliveryOwnReceiverApart
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T11:34:10.823111+00:00
-- url     : https://prove2.me/theorems/c7852281-7f29-5e4b-b686-4caac74747a3
-- title:
--   Tile.Construction.Intake.DeliveryOwnReceiverApart
-- statement:
--   The SELECT continuation and the dispatch trunk miss every own receiver role.
--
--   Definition layer of module `Tile.Construction.Intake.DeliveryOwnReceiverApart` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/DeliveryOwnReceiverApart.lean

import Definitions.hex_df.hex_da.Def_Tile_Construction_Prefix_Source
import Definitions.hex_b6.hex_77.Def_Tile_Construction_Intake_OwnIntakeCd

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryOwnReceiverApart

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.Bands

open Tile.Construction.Intake.OwnIntakeCd

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide)

open Tile.Construction.Passes.Out.OutgoingSource (StringMove NativeFrame)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

section Templates

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Passes.Out.BtermLiftJ (Pt)

/-- The CHAIN/return contacts modulo the column pitch. -/
def ContactB (k : CKind) (G : List Pt) (ok : CKind → ℤ → Bool) : Bool :=
  (chainTmpl k).all fun t => G.all fun a =>
    decide (t.2.1 = a.2.1 + 17 → t.2.2.1 = a.2.2 → (t.1 - a.1 + 1) % 32 = 0 →
      ok k (t.1 - a.1 + 1) = true)

def ok0 (k : CKind) (d : ℤ) : Bool :=
  (decide (k = .M) && decide (d = 32)) || (decide (k = .HE) && decide (d = -32))

def ok1 (k : CKind) (d : ℤ) : Bool := decide (k = .HE) && decide (d = -32)

def ok2 (_ : CKind) (_ : ℤ) : Bool := false

def okN0 (n : ℕ) (d : ℤ) : Bool :=
  (decide (n = 2) && decide (d = 32)) || (decide (n = 3) && decide (d = -32))

def okN1 (n : ℕ) (d : ℤ) : Bool := decide (n = 3) && decide (d = -32)

def okN2 (_ : ℕ) (_ : ℤ) : Bool := false

end Templates

section Q6

end Q6

section Parts

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Chain.Chain (mtail qtail wtail)

end Parts

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Roles

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Chain.Chain (mtail qtail wtail)

/-- The lane shape of an own receiver role: a CHAIN key, a point of height `≤ -2`, a Q6 cell
of a column `< C+2`, or a C′/D′ cell. -/
def RoleLane (n : ℕ) (q : Position 3) : Prop :=
  (∃ part ∈ ((.P, (Tile.Construction.Model.PayloadScale.r5C n : ℤ) + 2) ::
      (.F, (Tile.Construction.Model.PayloadScale.r5C n : ℤ) + 1) ::
      (mtail (Tile.Construction.Model.PayloadScale.r5C n) ++
          (qtail 2 (Tile.Construction.Model.PayloadScale.r5C n) ++
        wtail (Tile.Construction.Model.PayloadScale.r5C n)
            (Tile.Construction.Model.PayloadScale.r5M n))) : List (CKind × ℤ)),
      ∃ t ∈ chainTmpl part.1, q 0 = 32 * part.2 + t.1 ∧ q 1 = t.2.1 ∧ q 2 = t.2.2.1) ∨
  q 2 ≤ -2 ∨
  (∃ g < 7, ∃ u ∈ Tile.Construction.Prefix.Q6serGen.qgeom g, ∃ j : ℕ, j <
      Tile.Construction.Model.PayloadScale.r5C n + 2 ∧
      q 0 = u 0 + 32 * (j : ℤ) ∧ q 1 = u 1 ∧ q 2 = u 2) ∨
  CdLane (Tile.Construction.Model.PayloadScale.r5C n - Tile.Construction.Model.PayloadScale.r5M n)
      (q 0) (q 1) (q 2)

end Roles

/-- The trunk's lane shape. -/
def TrunkLane (n : ℕ) (q : Position 3) : Prop :=
  33 ≤ q 1 ∧ q 1 < 17 * hz n + 56 ∧ -1 ≤ q 2 ∧ q 0 ≤ 32 * Lz n + 17

section Cells

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P cellsM headCell sh routeM)

variable {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion} {side : Fin 4}
    {odd : Bool} {start : ℕ}

end Cells

section Trunk

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P cellsM headCell)

/-- A lane point of trunk shape. -/
def LanePt (context : ReceiverContext code) (p : Position 3) : Prop :=
  ∃ q, TrunkLane code.tiles.length q ∧ p = context.place q

open Tile.Construction.Passes.Fan.Route (routeColumn point headPoints)

end Trunk

section SelectCells

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P cellsM headCell sh)

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

end SelectCells

section Select

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P cellsM headCell)

end Select

end

end Tile.Construction.Intake.DeliveryOwnReceiverApart


