-- Prove2me | Definitions.hex_bd.hex_6b.Def_Tile_Construction_Dispatch_SamePath
-- name    : Tile_Construction_Dispatch_SamePath
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T03:37:14.312556+00:00
-- url     : https://prove2.me/theorems/bd6b211c-3a63-4813-bc4b-904628fdf37b
-- title:
--   Tile.Construction.Dispatch.SamePath
-- statement:
--   Same-path identity for old dispatch occurrences (AMB-PB, M3 §7.3).
--
--   Definition layer of module `Tile.Construction.Dispatch.SamePath` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Dispatch/SamePath.lean

import Definitions.hex_c7.hex_f8.Def_Tile_Construction_Passes_Delay_StationParents_grp

set_option autoImplicit false

namespace Tile.Construction.Dispatch.SamePath

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion EntryRef cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece CbpExit)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Trunk

variable (root : Root) (bay : Fin 3)

end Trunk

/-- The dispatch occurrences that the chosen trunk toward `bay` omits: FAN head cells after
the chosen bay's fork, and the gates of the other bays (paper P17). -/
def OffTrunk (bay : Fin 3) (d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence) :
    Prop :=
  (∃ (root : Root) (live : root.fanFinalState = .done),
      d.source = .fanHead root live ∧ Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay <
          d.index.val) ∨
  (∃ (root : Root) (live : root.fanFinalState = .done) (b : Fin 3),
      d.source = .fanGate root live b ∧ b ≠ bay)

end

end Tile.Construction.Dispatch.SamePath


