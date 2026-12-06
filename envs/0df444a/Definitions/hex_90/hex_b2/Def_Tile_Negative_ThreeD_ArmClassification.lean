-- Prove2me | Definitions.hex_90.hex_b2.Def_Tile_Negative_ThreeD_ArmClassification
-- name    : Tile_Negative_ThreeD_ArmClassification
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:54:06.858025+00:00
-- url     : https://prove2.me/theorems/90b28a4f-4cce-45fa-bf1d-6a526eb917d6
-- title:
--   Tile.Negative.ThreeD.ArmClassification
-- statement:
--   Exact arm classification for a three-dimensional simulator.
--
--   Definition layer of module `Tile.Negative.ThreeD.ArmClassification` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Negative/ThreeD/ArmClassification.lean

import Definitions.hex_23.hex_55.Def_Tile_Negative_PathReplay
import Definitions.hex_fe.hex_ea.Def_Tile_Negative_ThreeD_DoubleWindowBase
import Definitions.hex_2b.hex_c5.Def_Tile_Negative_ThreeD_ProductionCore
import Definitions.hex_ca.hex_9b.Def_Tile_Negative_ThreeD_Replay

namespace Tile

namespace Negative

namespace ThreeD

open ATAM

open Witness.T18

/-- A window is *patched in macro-row zero only* when it coincides with the
southeast slab at every cell whose macroblock lies outside macro-row zero.

The condition is a macro-ROW condition and must never be replaced by a macro
-height condition: the six-block critical region spans all three macro
-heights on purpose, so the analogous statement about
`Blocks.blockIndex scale p 2` is false at `z = ±1`. -/
def PatchedInBlockRowZero3 (scale : ℕ+) (cut : ℤ)
    (window : Geometry.Window 3) : Prop :=
  ∀ p : Geometry.Position 3, Blocks.blockIndex scale p 1 ≠ 0 →
    window p = southeastBase3 (Blocks.scaleInt scale * cut) 0 p

namespace Figure4PrefixGeometry3

section Margins

variable {PortState : Type*} {scale : ℕ+} {repeats short : ℕ}
  {cut delta : ℤ} {law : Model.InteractionLaw PortState}
  {assembly : ATAM.RawAssembly 3 PortState} {shape : Shape}

end Margins

end Figure4PrefixGeometry3

section Classification

variable {Label : Type*} {scale : ℕ+} {repeats short : ℕ} {cut delta : ℤ}
  {law : Model.InteractionLaw (GluePort Label)}
  {before hybrid finish : RawAssembly 3 (GluePort Label)}
  {shape target : Shape}
  {window : Geometry.Window 3}
  {R : Blocks.Representation 3 2 scale
    (TileType 3 (GluePort Label)) (TileType 2 (GluePort Glue))}

end Classification

section Interface

variable {Label : Type*} [DecidableEq Label] {S : System 3 Label} {scale : ℕ+}
  {repeats short : ℕ} {cut delta : ℤ} {shape : Shape}
  {window : Geometry.Window 3} {before hybrid finish : S.State}
  {R : Blocks.Representation 3 2 scale
    (TileType 3 (GluePort Label)) (TileType 2 (GluePort Glue))}

end Interface

end ThreeD

end Negative

end Tile


