-- Prove2me | Definitions.hex_53.hex_3f.Def_Tile_Construction_Passes_Delay_Lineage
-- name    : Tile_Construction_Passes_Delay_Lineage
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:16:47.947752+00:00
-- url     : https://prove2.me/theorems/533fb3ad-3d02-4871-92bb-842a93e04af2
-- title:
--   Tile.Construction.Passes.Delay.Lineage
-- statement:
--   Actual DELAY lineages are stoppable and bounded.
--
--   Definition layer of module `Tile.Construction.Passes.Delay.Lineage` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/Lineage.lean

import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Lineage

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Delay.Generation

/-- The DELAY readiness of a run context. -/
def DelayReady (ctx : RunContext) : Prop :=
  DelayBounded ctx ∧
  (∀ run : DelayRun, ctx.kind = .delay run → Stoppable run.original.bits) ∧
  (∀ (pass : Fin 3) (mode p : Bool), ctx.kind = .tdm pass mode p → Stoppable ctx.word.bits)

abbrev sinkState : Tile.Construction.Travel.TrvControl.State := ⟨11, by decide⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tile.Construction.Passes.Delay.Lineage


