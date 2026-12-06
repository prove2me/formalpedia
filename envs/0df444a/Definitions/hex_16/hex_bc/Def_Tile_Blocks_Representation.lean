-- Prove2me | Definitions.hex_16.hex_bc.Def_Tile_Blocks_Representation
-- name    : Tile_Blocks_Representation
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:05:49.505586+00:00
-- url     : https://prove2.me/theorems/16bc537c-0f6f-4aec-863b-7734ac5f8eeb
-- title:
--   Tile.Blocks.Representation
-- statement:
--   Monotone macroblock representations.
--
--   Definition layer of module `Tile.Blocks.Representation` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Blocks/Representation.lean

import Definitions.hex_69.hex_fb.Def_Tile_Blocks_Content
import Definitions.hex_76.hex_f7.Def_Tile_Blocks_Embedding
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod

namespace Tile

namespace Blocks

/-- A valid local macroblock decoder.  Validity quantifies over all finite
contents, not merely contents reached by a particular simulator. -/
structure Representation (simulatorDim targetDim : ℕ) (scale : ℕ+)
    (simulatorTile targetTile : Type*) where
  decode : Content simulatorDim scale simulatorTile → Option targetTile
  valid : ∀ {small large target},
    Configuration.IsSubconfiguration small large →
      decode small = some target → decode large = some target

namespace Representation

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

/-- Optional construction invariant: the empty macroblock represents empty
space.  This is not a consequence of representation validity. -/
def EmptyUndefined
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile) :
    Prop :=
  R.decode Configuration.empty = none

/-- Apply a local decoder to every canonical embedded target macroblock.
Off-slice simulator macroblocks are intentionally not sampled. -/
def represented
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile) :
    Configuration (Geometry.Position targetDim) targetTile := fun q =>
  R.decode (extract scale simulator (slice.embed q))

@[simp]
theorem represented_apply
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (q : Geometry.Position targetDim) :
    R.represented slice simulator q =
      R.decode (extract scale simulator (slice.embed q)) := rfl

end Representation

end Blocks

end Tile


