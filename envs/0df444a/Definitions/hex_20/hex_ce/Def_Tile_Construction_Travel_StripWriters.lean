-- Prove2me | Definitions.hex_20.hex_ce.Def_Tile_Construction_Travel_StripWriters
-- name    : Tile_Construction_Travel_StripWriters
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:11:53.278705+00:00
-- url     : https://prove2.me/theorems/20cef8f5-e24e-56bb-ba2b-b7f14d4fb365
-- title:
--   Tile.Construction.Travel.StripWriters
-- statement:
--   TRAVEL → (TRAVEL | DELAY | TDM | TDN): the next strip is written by the completed TRAVEL pass.
--
--   Definition layer of module `Tile.Construction.Travel.StripWriters` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/StripWriters.lean

import Definitions.hex_91.hex_1e.Def_Tile_Construction_Passes_Cbp_MaterialStep_grp

set_option autoImplicit false

namespace Tile.Construction.Travel.StripWriters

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
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The TRAVEL station family of one word, parity and mode. -/
def travelFamily (word : WordVersion) (parity : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) : StationFamily code hcode hseed word.bits.length
        where
  st c := .travelStation word parity mode c
  notOut _ := trivial
  join c b h _ := by
    cases h with
    | travelNext _ _ _ c' _ column => exact ⟨c', column.symm, rfl⟩
  notEntry c r hr pos := by
    intro h
    simp only [IsEntry, hr] at h
    omega

end Tile.Construction.Travel.StripWriters


