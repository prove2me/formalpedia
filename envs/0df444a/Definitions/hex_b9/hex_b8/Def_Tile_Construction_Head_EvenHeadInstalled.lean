-- Prove2me | Definitions.hex_b9.hex_b8.Def_Tile_Construction_Head_EvenHeadInstalled
-- name    : Tile_Construction_Head_EvenHeadInstalled
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:11:17.096984+00:00
-- url     : https://prove2.me/theorems/b9b88721-ae46-54db-904e-3131c3c1ee7b
-- title:
--   Tile.Construction.Head.EvenHeadInstalled
-- statement:
--   Installed even HEAD LN receiver, exact Q6E frame fibre, and initial base.
--
--   Definition layer of module `Tile.Construction.Head.EvenHeadInstalled` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Head/EvenHeadInstalled.lean

import Definitions.hex_89.hex_1d.Def_Tile_Construction_Head_EvenOutRegistration_grp

set_option autoImplicit false

namespace Tile.Construction.Head.EvenHeadInstalled

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic Tile.Construction.Orientation.Heads

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Platform.Construction.simulator

abbrev receiverBase : PhysicalTile 3 String := Tile.Construction.Head.EvenHeadStation.receiver

def receiver (turn : Fin 4) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile turn receiverBase

def receiverPred (turn : Fin 4) : Direction 3 :=
  Tile.Construction.FrameZero.ProbeTailOwnFibre.turn turn xm

end Tile.Construction.Head.EvenHeadInstalled


