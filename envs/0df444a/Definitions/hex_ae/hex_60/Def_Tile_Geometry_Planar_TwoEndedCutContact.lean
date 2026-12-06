-- Prove2me | Definitions.hex_ae.hex_60.Def_Tile_Geometry_Planar_TwoEndedCutContact
-- name    : Tile_Geometry_Planar_TwoEndedCutContact
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:25:36.769294+00:00
-- url     : https://prove2.me/theorems/ae604403-a79a-4ea3-a69d-491c3ab1cd6c
-- title:
--   Tile.Geometry.Planar.TwoEndedCutContact
-- statement:
--   Contact and turn adapters of a two-ended cut.
--
--   Definition layer of module `Tile.Geometry.Planar.TwoEndedCutContact` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/Geometry/Planar/TwoEndedCutContact.lean

import Definitions.hex_55.hex_a7.Def_Tile_Geometry_Planar_TwoEndedCutSides
import Definitions.hex_d8.hex_8c.Def_Tile_Geometry_Planar_Turn
import Definitions.hex_5f.hex_e8.Def_Tile_Geometry_Planar_Visibility

namespace Tile

namespace Geometry

namespace Planar

namespace TwoEndedCut

variable (κ : TwoEndedCut)

/-- A step is `ℓ`-labelled: it traverses a cut edge or an edge whose two flanks have side
parity `ℓ`. -/
def LabStep (ℓ : ZMod 2) (p q : Point) : Prop :=
  ∃ e : UnitEdge, e.Traverses p q ∧
    (κ.isCutEdge e ∨ (κ.sideParity e.flankLo = ℓ ∧ κ.sideParity e.flankHi = ℓ))

/-- **G1.16′ (definition).** The step `p → q` is `κ`-right if the edge it traverses is. -/
def RightStep (p q : Point) : Prop := ∃ e : UnitEdge, e.Traverses p q ∧ κ.RightEdge e

end TwoEndedCut

namespace TwoEndedCut

variable (κ : TwoEndedCut)

end TwoEndedCut

namespace TwoEndedCut

variable (κ : TwoEndedCut)

end TwoEndedCut

namespace TwoEndedCut

variable (κ : TwoEndedCut)

end TwoEndedCut

end Planar

end Geometry

end Tile


