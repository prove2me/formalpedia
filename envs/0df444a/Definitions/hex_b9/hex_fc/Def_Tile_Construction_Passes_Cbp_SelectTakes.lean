-- Prove2me | Definitions.hex_b9.hex_fc.Def_Tile_Construction_Passes_Cbp_SelectTakes
-- name    : Tile_Construction_Passes_Cbp_SelectTakes
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T07:38:25.158183+00:00
-- url     : https://prove2.me/theorems/b9fc933c-d684-5231-bd94-3bc7adcd9c60
-- title:
--   Tile.Construction.Passes.Cbp.SelectTakes
-- statement:
--   C5 existence on the installed CBP arrays: each of the four semantic TAKE.
--
--   Definition layer of module `Tile.Construction.Passes.Cbp.SelectTakes` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Cbp/SelectTakes.lean

import Definitions.hex_61.hex_ba.Def_Tile_Construction_Passes_Delay_DepositRepairContacts_grp

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.SelectTakes

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Passes.Cbp.Residue

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- Header bit and a symbol prefix, read with the plain act. -/
def headPairs (pre : List Sym) : List (Bool × Bool) :=
  (true,false) :: actBitsF (fun _ => Act.skip) Data.q0 pre

/-- Counter prefix and a LIVE segment, with no record read yet. -/
def preClear : List Sym := takenBody.take 33 ++ [Sym.SEG true]

/-- Counter prefix, the two records and the LIVE segment. -/
def preSet : List Sym := takenBody.take 36

def clearState : SState := ⟨Data.q0.b0,true,true,0,Data.q0.taken⟩

def setState : SState := ⟨true,true,true,0,Data.q0.taken⟩

end Tile.Construction.Passes.Cbp.SelectTakes


