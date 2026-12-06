-- Prove2me | Definitions.hex_d6.hex_74.Def_Tile_Negative_ThreeD_Confinement
-- name    : Tile_Negative_ThreeD_Confinement
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:38:20.374226+00:00
-- url     : https://prove2.me/theorems/d6740366-d996-4d10-b85b-64e961d76492
-- title:
--   Tile.Negative.ThreeD.Confinement
-- statement:
--   Joining `z`-confinement to the repaired critical region.
--
--   Definition layer of module `Tile.Negative.ThreeD.Confinement` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Negative/ThreeD/Confinement.lean

import Definitions.hex_e7.hex_50.Def_Tile_Negative_ThreeD_Clean
import Definitions.hex_d4.hex_63.Def_Tile_Negative_ThreeD_Critical

namespace Tile

namespace Negative

namespace ThreeD

open ATAM

section Confinement

variable {scale : ℕ+} {column : ℤ} {SimulatorTile TargetTile : Type*}
  {simulator : Configuration (Geometry.Position 3) SimulatorTile}
  {target : Configuration (Geometry.Position 2) TargetTile}

/-- An occupied cell whose macroblock has the right column and macro-row `0`
lies in the repaired six-block critical region.

The macro-height is *not* a hypothesis: cleanliness supplies it.  This is the
form in which a window-override or first-event classification meets the
region — it knows the column and the row, and must not be forced to rediscover
the height bound. -/
theorem inCriticalBox3_of_occupied_of_blockRow_zero
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator target)
    {p : Geometry.Position 3}
    (hoccupied : Blocks.OccupiedBlock scale simulator
      (Blocks.blockIndex scale p))
    (hcolumn : Blocks.blockIndex scale p 0 = column - 1 ∨
      Blocks.blockIndex scale p 0 = column)
    (hrow : Blocks.blockIndex scale p 1 = 0) :
    InCriticalBox3 scale column p := by
  obtain ⟨hlow, hhigh⟩ :=
    occupiedBlock_height_bounds_of_mapsCleanly hclean hoccupied
  refine ⟨Blocks.blockIndex scale p 2, hlow, hhigh, ?_⟩
  rcases hcolumn with hwest | heast
  · left
    funext i
    fin_cases i <;> simp [hwest, hrow]
  · right
    funext i
    fin_cases i <;> simp [heast, hrow]

/-- Occupancy of *some* macroblock over a given horizontal position forces
occupancy at one of the three legal macro-heights.  This is the form the
flagpole-occupancy predicate `FlagpoleColumnOccupied3` is established in: a
decoded flagpole gives an occupied block whose height is not known a priori. -/
theorem flagpoleColumnOccupied3_of_occupiedBlock
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator target)
    {b : Geometry.Position 3}
    (hoccupied : Blocks.OccupiedBlock scale simulator b)
    (hcolumn : b 0 = column + 1) (hrow : b 1 = 0) :
    FlagpoleColumnOccupied3 scale column simulator := by
  obtain ⟨hlow, hhigh⟩ :=
    occupiedBlock_height_bounds_of_mapsCleanly hclean hoccupied
  refine ⟨b 2, hlow, hhigh, ?_⟩
  have hb : b = ![column + 1, 0, b 2] := by
    funext i
    fin_cases i <;> simp [hcolumn, hrow]
  rwa [← hb]

/-- Contrapositive seam, in the form the window and replay classifications use:
a macroblock at a remote macro-height is empty, so it can be dismissed without
any reference to the critical region at all. -/
theorem not_occupiedBlock_of_blockHeight_remote
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator target)
    {b : Geometry.Position 3} (hremote : b 2 < -1 ∨ 1 < b 2) :
    ¬Blocks.OccupiedBlock scale simulator b := by
  intro hoccupied
  obtain ⟨hlow, hhigh⟩ :=
    occupiedBlock_height_bounds_of_mapsCleanly hclean hoccupied
  omega

end Confinement

end ThreeD

end Negative

end Tile


