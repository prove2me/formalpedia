-- Prove2me | Definitions.hex_ca.hex_9b.Def_Tile_Negative_ThreeD_Replay
-- name    : Tile_Negative_ThreeD_Replay
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:44:53.090098+00:00
-- url     : https://prove2.me/theorems/ca9b7cf5-518b-44d9-ae46-3b46ddd5f2f3
-- title:
--   Tile.Negative.ThreeD.Replay
-- statement:
--   The three-dimensional replay endpoint layer.
--
--   Definition layer of module `Tile.Negative.ThreeD.Replay` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Negative/ThreeD/Replay.lean

import Definitions.hex_d6.hex_74.Def_Tile_Negative_ThreeD_Confinement

namespace Tile

namespace Negative

namespace ThreeD

open ATAM

open Witness.T18

/-- **Arm-row agreement in three dimensions.**  Two physical simulator
assemblies agree at every cell whose macroblock lies in one of the two arm macro
-rows.

*Why there is no macro-height quantifier, argued from the geometry.*  The
condition selects cells by their macro-**row** `Blocks.blockIndex scale p 1`
alone, and `p` ranges over all of `ℤ³`; the predicate therefore already
quantifies over every macro-height, including the two shadow heights `z = ±1`
and the remote heights `|z| ≥ 2`.  Adding a height hypothesis would *weaken*
the invariant, and weaken it in precisely the direction this module exists to
repair: a shadow cell of an arm block would be allowed to change silently.

Nor is the unrestricted form harder to establish.  The obligation a replay
discharges is that its placements all lie in macro-rows `-1 .. 1`; that
statement is about the row coordinate only and is insensitive to the height,
so the proof that arms are untouched never inspects `z`.  The height enters the
argument from the opposite side — cleanliness bounds it — and
`armRowsUnchanged3_of_nearSlice` below shows the two forms coincide for clean
assemblies anyway.  The correct choice is thus the strong one. -/
def ArmRowsUnchanged3 {Label : Type*} (scale : ℕ+)
    (before after : RawAssembly 3 (GluePort Label)) : Prop :=
  ∀ p, (Blocks.blockIndex scale p 1 = 3 ∨
      Blocks.blockIndex scale p 1 = -3) →
    after p = before p

section ExitFamilies

variable {scale : ℕ+} {SimulatorLabel : Type*}
  (R : Blocks.Representation 3 2 scale
    (TileType 3 (GluePort SimulatorLabel)) (TileType 2 (GluePort Glue)))
  (simulator : RawAssembly 3 (GluePort SimulatorLabel))
  (shape : Shape) {top bottom : ℕ}

end ExitFamilies

/-- The union of the three forbidden exit families: the two north-port columns
of the shortened keystone box, the two south-port columns of the original
keystone box, and the two normalized first-placement locations in the flagpole
block.  Only the first two are the arm exits the source reads off Figure 7; the
flagpole family is the condition-(2) endpoint from the preceding paragraph. -/
def FigureSevenExit (top bottom : ℕ) (p : Geometry.Position 2) : Prop :=
  upperExitFamily bottom p ∨ lowerExitFamily top p ∨
    tailExitFamily top bottom p

section Packaged

variable {scale : ℕ+} {SimulatorLabel : Type*}
  (R : Blocks.Representation 3 2 scale
    (TileType 3 (GluePort SimulatorLabel)) (TileType 2 (GluePort Glue)))
  (simulator : RawAssembly 3 (GluePort SimulatorLabel))
  (shape : Shape) {top bottom : ℕ}

end Packaged

section Productions

variable {scale : ℕ+} {SimulatorLabel : Type*} [DecidableEq SimulatorLabel]
  {simulatorSystem : System 3 SimulatorLabel}
  {R : Blocks.Representation 3 2 scale
    (TileType 3 (GluePort SimulatorLabel)) (TileType 2 (GluePort Glue))}

end Productions

end ThreeD

end Negative

end Tile


