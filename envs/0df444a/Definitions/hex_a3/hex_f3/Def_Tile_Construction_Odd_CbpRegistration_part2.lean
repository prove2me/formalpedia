-- Prove2me | Definitions.hex_a3.hex_f3.Def_Tile_Construction_Odd_CbpRegistration_part2
-- name    : Tile_Construction_Odd_CbpRegistration_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-27T20:18:12.17104+00:00
-- url     : https://prove2.me/theorems/a3f3dcd8-7b9e-59a0-b458-5fb53dcc9fdc
-- title:
--   Tile.Construction.Odd.CbpRegistration (part 2)
-- statement:
--   Actual odd CBP station-parent registration.
--
--   Part 2 of the definition layer of module `Tile.Construction.Odd.CbpRegistration` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names. It imports the statement(s) of `Tile_Construction_Odd_CbpRegistration_Elbow_stock_image`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Odd/CbpRegistration.lean

import Theorems.hex_aa.hex_c1.Thm_Tile_Construction_Odd_CbpRegistration_Elbow_stock_image

set_option autoImplicit false

namespace Tile.Construction.Odd.CbpRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin EntryRef CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Occurrence SourcePiece Root CbpExit SourceSuccessor)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Select.Select.Data (occList)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

namespace Elbow

theorem lu_mem (side : Fin 4) (state : Nat)
    (hs : state < (Tile.Construction.Family.Select.oddData side).n) :
    (Tile.Construction.Family.Select.oddData side).luTile state ∈
        (Tile.Construction.Family.Select.oddData side).elbow.stock := by
  have old : (Tile.Construction.Family.Select.oddData side).luTile state ∈
      (Tile.Construction.Family.Select.oddData side).stock := by
    rw [data_table] at hs ⊢
    exact (Tile.Construction.Align.Chain.oddTable side).base.wf.luTile_mem state hs
  obtain ⟨v,hv,ht⟩ := stock_image side _ old
  have he : v = (Tile.Construction.Family.Select.oddData side).luTile state :=
      ht.unique (lu_transport side state)
  exact he ▸ hv

/-- The auxiliary numeric system has exactly the installed post-elbow
stock and the original start LU seed. No source generator is replaced. -/
def numeric_system (side : Fin 4) : System 3 Label :=
  Tile.Construction.Travel.TdnJ.oneTileSystem physics
      (Tile.Construction.Family.Select.oddData side).elbow.stock
    ((Tile.Construction.Family.Select.oddData side).luTile
        (Tile.Construction.Align.Chain.oddTable side).selS.val)
    (lu_mem side _ (by rw [data_table]; exact (Tile.Construction.Align.Chain.oddTable
        side).selS.isLt))

/-- The full-tile image is chosen only from the proved image theorem.
The membership branch is logical; no inventory is computed. -/
def tileMap (side : Fin 4) (u : PTile) : PTile :=
  if h : u ∈ (Tile.Construction.Family.Select.oddData side).stock then
      Classical.choose (stock_image side u h) else u

def mapMove (side : Fin 4) (read : Bool) (m : PhysicalMove 3 Label) :
    PhysicalMove 3 Label := (cellMap read m.1,tileMap side m.2)

end Elbow

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

end

end Tile.Construction.Odd.CbpRegistration


