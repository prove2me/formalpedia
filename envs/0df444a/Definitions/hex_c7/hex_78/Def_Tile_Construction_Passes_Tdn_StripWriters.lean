-- Prove2me | Definitions.hex_c7.hex_78.Def_Tile_Construction_Passes_Tdn_StripWriters
-- name    : Tile_Construction_Passes_Tdn_StripWriters
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:58:03.626983+00:00
-- url     : https://prove2.me/theorems/c77887f4-e317-5eac-a25d-82d188938990
-- title:
--   Tile.Construction.Passes.Tdn.StripWriters
-- statement:
--   TDN.j → TDN.(j+1): the next strip is written by the actual completed TDN.j pass.
--
--   Definition layer of module `Tile.Construction.Passes.Tdn.StripWriters` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdn/StripWriters.lean

import Definitions.hex_91.hex_1e.Def_Tile_Construction_Passes_Cbp_MaterialStep_grp

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StripWriters

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingPassWriters

open Tile.Construction.Passes.Out.OutgoingStationChain

open Tile.Construction.Passes.Out.OutgoingStripCover

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- The TDN station family of one word, pass and parity. -/
def tdnFamily (word : WordVersion) (pass : Fin 12) (parity : Bool) :
    StationFamily code hcode hseed word.bits.length where
  st c := .tdnStation word pass parity c
  notOut _ := trivial
  join c b h _ := by
    cases h with
    | tdnNext _ _ _ c' _ column => exact ⟨c', column.symm, rfl⟩
  notEntry c r hr pos := by
    intro h
    simp only [IsEntry, hr] at h
    omega

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tile.Construction.Passes.Tdn.StripWriters


