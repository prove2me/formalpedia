-- Prove2me | Definitions.hex_d9.hex_c5.Def_Tile_Negative_Elimination
-- name    : Tile_Negative_Elimination
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:26:28.090259+00:00
-- url     : https://prove2.me/theorems/d9c5f621-b644-431c-a1de-009ef60584aa
-- title:
--   Tile.Negative.Elimination
-- statement:
--   Clean-map eliminators for the Figure-4 geometry.
--
--   Definition layer of module `Tile.Negative.Elimination` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Negative/Elimination.lean

import Definitions.hex_0d.hex_7a.Def_Tile_Witness_T18_Envelope

namespace Tile

namespace Negative

open Witness.T18

variable {scale : ℕ+} {SimulatorTile : Type*}
  {simulator : Configuration (Geometry.Position 2) SimulatorTile}

theorem point_ne_origin_of_x_ge_two {x y : ℤ} (hx : 2 ≤ x) :
    point x y ≠ (Geometry.Position.origin : Geometry.Position 2) := by
  intro horigin
  have hcoordinates := point_eq_origin.mp horigin
  omega

/-- E1: every simulator macroblock in the one-row-high central moat, with one
clear column on each side, is empty. -/
theorem figure4InteriorMoat_empty {shape : Shape} {repeats : ℕ}
    (hshape : shape.PreFlagpole repeats)
    (hclean : Blocks.MapsCleanlyTo scale (Blocks.SliceEmbedding.sameDimension 2)
      simulator (shapeAssembly shape))
    {x y : ℤ} (hwest : 2 ≤ x) (heast : x ≤ (repeats : ℤ) - 1)
    (hbottom : -1 ≤ y) (htop : y ≤ 1) :
    ¬Blocks.OccupiedBlock scale simulator (point x y) := by
  apply hclean.not_occupiedBlock_of_forall_not_withinOneFace
    (point_ne_origin_of_x_ge_two hwest)
  intro q hq
  simpa only [Blocks.SliceEmbedding.sameDimension_embed] using
    hshape.no_target_neighbor_interiorMoat hwest heast hbottom htop q hq

/-- E5/E6: starting two columns beyond the possible finger/keystone column,
all simulator macroblocks are empty. -/
theorem figure4FarEast_empty {shape : Shape} {repeats : ℕ}
    (hshape : shape.PreFlagpole repeats)
    (hclean : Blocks.MapsCleanlyTo scale (Blocks.SliceEmbedding.sameDimension 2)
      simulator (shapeAssembly shape))
    {x y : ℤ} (heast : (repeats : ℤ) + 3 ≤ x) :
    ¬Blocks.OccupiedBlock scale simulator (point x y) := by
  have hwest : 2 ≤ x := by omega
  apply hclean.not_occupiedBlock_of_forall_not_withinOneFace
    (point_ne_origin_of_x_ge_two hwest)
  intro q hq
  simpa only [Blocks.SliceEmbedding.sameDimension_embed] using
    hshape.no_target_neighbor_farEast heast q hq

/-- Southern half of E7. -/
theorem figure4FarSouth_empty {shape : Shape} {repeats : ℕ}
    (hshape : shape.PreFlagpole repeats)
    (hclean : Blocks.MapsCleanlyTo scale (Blocks.SliceEmbedding.sameDimension 2)
      simulator (shapeAssembly shape))
    {x y : ℤ} (hx : x ≠ 0) (hsouth : y ≤ -5) :
    ¬Blocks.OccupiedBlock scale simulator (point x y) := by
  apply hclean.not_occupiedBlock_of_forall_not_withinOneFace
  · intro horigin
    exact hx (point_eq_origin.mp horigin).1
  · intro q hq
    simpa only [Blocks.SliceEmbedding.sameDimension_embed] using
      hshape.no_target_neighbor_farSouth hsouth q hq

end Negative

end Tile


