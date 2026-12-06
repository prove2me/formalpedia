-- Prove2me | Definitions.hex_6d.hex_12.Def_Tile_Construction_Orientation_OddselEarly
-- name    : Tile_Construction_Orientation_OddselEarly
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-27T19:25:10.690997+00:00
-- url     : https://prove2.me/theorems/6d121b8b-779d-51cd-9aaf-30c5bde3e65d
-- title:
--   Tile.Construction.Orientation.Oddsel early part
-- statement:
--   Orientation cone: the original odd SELECT stations and elbow.
--
--   Definition layer of module `Tile.Construction.Orientation.Oddsel` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the declarations of the module that the proofs of its theorem nodes use, placed before the first declaration that needs a theorem node, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/Oddsel.lean

import Theorems.hex_aa.hex_c1.Thm_Tile_Construction_Odd_CbpRegistration_Elbow_stock_image
import Definitions.hex_d5.hex_52.Def_Tile_Construction_Orientation_Keyed
import Definitions.hex_41.hex_8a.Def_Tile_Construction_Orientation_Projection_grp

set_option autoImplicit false

namespace Tile.Construction.Orientation.Oddsel

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select

open Tile.Construction.Select.Select.Data (occList)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Labels.SelExhaustion (σk)

open Tile.Construction.Orientation.SelectOccurrence (Occurrence)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

noncomputable section

abbrev OddOccurrence (k : Fin 4) := Occurrence (Tile.Construction.Family.Select.oddData k).elbow

abbrev OldOccurrence (k : Fin 4) := Occurrence (Tile.Construction.Family.Select.oddData k)

namespace Transport

open Tile.Construction.Odd.CbpRegistration.Elbow

open Tile.Construction.Passes.Cbp.StationLinks

def tileMap (k : Fin 4) (u : PTile) : PTile :=
  if h : u ∈ (Tile.Construction.Family.Select.oddData k).stock then
    Classical.choose (stock_image k u h) else u

def mapMove (k : Fin 4) (read : Bool) (m : Position 3 × PTile) :
    Position 3 × PTile := (cellMap read m.1, tileMap k m.2)

/-- The row of an old occurrence is a row of the elbow data. -/
theorem mapOcc_row_mem {k : Fin 4} (o : OldOccurrence k) :
    o.row ∈ (Tile.Construction.Family.Select.oddData k).elbow.rows := by
  rw [Tile.Construction.Passes.Cbp.Elbow.rows_elbow]
  exact o.row_mem

end Transport

namespace OddOccurrence

variable {k : Fin 4}

end OddOccurrence

namespace OddSupport

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

end OddSupport

namespace OldReceiver

end OldReceiver

namespace OldReceiver

end OldReceiver

namespace OldReceiver

end OldReceiver

namespace OddHead

open Tile.Construction.Orientation.SelectOddExtras (sourceHead sourceBlank)

open Tile.Construction.Family.SelectKeyedRoute (Key)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Labels.SelExhaustion (σk σk_symm)

open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)

open Tile.Construction.Orientation.Projection

open Tile.Construction.Passes.Delay.DepositRepairStock (PortCover)

end OddHead

end

end Tile.Construction.Orientation.Oddsel


