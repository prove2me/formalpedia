-- Prove2me | Definitions.hex_9d.hex_db.Def_Tile_Construction_Orientation_Deposit
-- name    : Tile_Construction_Orientation_Deposit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:40:04.972179+00:00
-- url     : https://prove2.me/theorems/9ddb58c4-0552-5f5b-8bdf-62d14bfbf24f
-- title:
--   Tile.Construction.Orientation.Deposit
-- statement:
--   Complete local all-stock contact split for the inserted N generator.
--
--   Definition layer of module `Tile.Construction.Orientation.Deposit` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/Deposit.lean

import Definitions.hex_41.hex_8a.Def_Tile_Construction_Orientation_Projection_grp

set_option autoImplicit false

namespace Tile.Construction.Orientation.Deposit

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositRepairContacts

open Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Orientation.Projection

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock starInventory E N
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Platform.Construction.simulator

def input (a : Params) (turn : Fin 4) (i : Fin (newPoints a).length) : Direction 3 :=
  (Tile.Construction.Family.FrameAction.standard String).rotDir turn (newInputFace a i)

theorem input_face (a : Params) (turn : Fin 4) (i : Fin (newPoints a).length) :
    newTile a turn i (input a turn i) =
      some (Tile.Construction.Family.F0DelayTagged.render
        ((Tile.Construction.Family.FrameAction.standard String).rotLabel turn (newInput a i))) := by
  rw [newTile,renderTile_face]
  simp only [input,Equiv.symm_apply_apply,newTaggedTile,serialPort_input,Option.map_some]

theorem nonblank (a : Params) (turn : Fin 4) (i : Fin (newPoints a).length) :
    Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.nonblank (newTile a turn i) = true :=
  nonblank_of_face _ (input a turn i) _ (input_face a turn i)

/-- An installed N generator, with membership in the exact fixed carrier. -/
noncomputable def paperTile (a : Params) (turn : Fin 4) (i : Fin (newPoints a).length) :
    Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile :=
  ⟨newTile a turn i,(mem_nonblankStock_iff _).mpr
    ⟨Tile.Construction.Passes.Delay.DepositRepairStock.new_mem_star a turn i,nonblank a turn i⟩⟩

/-- Source-specified children; no child is chosen from an arbitrary stock
witness. Each boundary constructor retains the actual deposit-key equation. -/
inductive Exit (a : Params) (turn : Fin 4) (i : Fin (newPoints a).length) where
  | internal (next : i.val + 1 < (newPoints a).length)
  | tail (ph : Nat) (bit first : Bool)
      (key_eq : key a = .deposit ph bit first false)
      (last : ¬ i.val + 1 < (newPoints a).length)
  | travel (ph : Nat) (bit first : Bool)
      (key_eq : key a = .deposit ph bit first true)
      (last : ¬ i.val + 1 < (newPoints a).length)

def Exit.tile {a : Params} {turn : Fin 4} {i : Fin (newPoints a).length} :
    Exit a turn i → PhysicalTile 3 String
  | .internal h => newTile a turn ⟨i.val+1,h⟩
  | .tail _ _ _ _ _ => dlyRenderedTile turn
      (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile a.1 a.2.1 (key a))
  | .travel ph _ _ _ _ => Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU
                              ((1 : Fin 4)+turn)
      a.1 (uniformLaunch a.2.1 ph)

def Exit.input {a : Params} {turn : Fin 4} {i : Fin (newPoints a).length} :
    Exit a turn i → Direction 3
  | .internal h => Tile.Construction.Orientation.Deposit.input
      a turn ⟨i.val+1,h⟩
  | .tail _ _ _ _ _ => (Tile.Construction.Family.FrameAction.standard String).rotDir turn xp
  | .travel _ _ _ _ _ => zm

end Tile.Construction.Orientation.Deposit


