-- Prove2me | Definitions.hex_2b.hex_c5.Def_Tile_Negative_ThreeD_ProductionCore
-- name    : Tile_Negative_ThreeD_ProductionCore
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:44:20.816405+00:00
-- url     : https://prove2.me/theorems/2bc54d36-2150-4b40-8a75-b680db3335bd
-- title:
--   Tile.Negative.ThreeD.ProductionCore
-- statement:
--   Selecting the first critical run of a three-dimensional simulator.
--
--   Definition layer of module `Tile.Negative.ThreeD.ProductionCore` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Negative/ThreeD/ProductionCore.lean

import Definitions.hex_9e.hex_ce.Def_Tile_Negative_ProductionCore
import Definitions.hex_d6.hex_74.Def_Tile_Negative_ThreeD_Confinement

namespace Tile

namespace Negative

namespace ThreeD

open ATAM

open Witness.T18

/-- The canonical embedding of a planar target macroblock address. -/
@[simp]
theorem embed_point (x y : ℤ) :
    Blocks.SliceEmbedding.plane2In3.embed (point x y) = ![x, y, 0] := rfl

/-- Data retained after coverage, finite-stage capture, and least-critical
selection, for a three-dimensional simulator.

The stored critical run is selected against `CriticalEvent3`, i.e. against the
*repaired* six-block region and the three-shell flagpole column, so the
`before` state of `critical` is genuinely free of every off-slice bypass — not
merely of the planar event drawn on page 20. -/
structure CoveredFirstCriticalRun3
    {Label : Type*} [DecidableEq Label]
    (S : System 3 Label) (scale : ℕ+) (repeats : ℕ)
    (R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label))
      (TileType 2 (GluePort Glue))) where
  critical : FirstCriticalRunData3 S scale ((repeats : ℤ) + 1)
  final_producible : S.Producible critical.final
  represented_final :
    R.represented Blocks.SliceEmbedding.plane2In3 critical.final.1 =
      shapeAssembly (equalFlaggedShape repeats)
  emptyUndefined : R.EmptyUndefined

end ThreeD

end Negative

end Tile


