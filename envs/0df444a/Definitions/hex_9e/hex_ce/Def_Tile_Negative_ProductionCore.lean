-- Prove2me | Definitions.hex_9e.hex_ce.Def_Tile_Negative_ProductionCore
-- name    : Tile_Negative_ProductionCore
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:27:39.133294+00:00
-- url     : https://prove2.me/theorems/9ece9a79-6276-4f21-8612-94ed2e397ecf
-- title:
--   Tile.Negative.ProductionCore
-- statement:
--   Selecting the first critical run from production semantics.
--
--   Definition layer of module `Tile.Negative.ProductionCore` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Negative/ProductionCore.lean

import Definitions.hex_ac.hex_be.Def_Tile_Negative_Critical
import Definitions.hex_1b.hex_01.Def_Tile_Simulation_Productions
import Definitions.hex_61.hex_96.Def_Tile_Witness_T18_Frontier
import Definitions.hex_0d.hex_7a.Def_Tile_Witness_T18_Envelope

namespace Tile

namespace Negative

open ATAM

open Witness.T18

/-- The finite equal-arm target result used to select a simulator preimage. -/
def equalFlaggedShape (repeats : ℕ) : Shape :=
  ⟨.tip repeats, .tip repeats, .flag repeats⟩

/-- Data retained after coverage, finite-stage capture, and least-critical
selection. -/
structure CoveredFirstCriticalRun
    {Label : Type*} [DecidableEq Label]
    (S : System 2 Label) (scale : ℕ+) (repeats : ℕ)
    (R : Blocks.Representation 2 2 scale
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort Glue))) where
  critical : FirstCriticalRunData S scale ((repeats : ℤ) + 1)
  final_producible : S.Producible critical.final
  represented_final :
    R.represented (Blocks.SliceEmbedding.sameDimension 2) critical.final.1 =
      shapeAssembly (equalFlaggedShape repeats)
  emptyUndefined : R.EmptyUndefined

end Negative

end Tile


