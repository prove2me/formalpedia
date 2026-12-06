-- Prove2me | Definitions.hex_bf.hex_6a.Def_Tile_Witness_T18_Audit
-- name    : Tile_Witness_T18_Audit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:09:55.546803+00:00
-- url     : https://prove2.me/theorems/bf6a1501-91b3-4e20-beef-125888c6671e
-- title:
--   Tile.Witness.T18.Audit
-- statement:
--   Reflected audit of the Figure-4 payload.
--
--   Definition layer of module `Tile.Witness.T18.Audit` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Witness/T18/Audit.lean

import Definitions.hex_55.hex_90.Def_Tile_Witness_T18_Table
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Tile

namespace Witness

namespace T18

open ATAM

/-- An oriented role match uses the actual standard aTAM interaction law. -/
def PositiveMatch (left : Role) (direction : Geometry.Direction 2)
    (right : Role) : Prop :=
  0 < gluePhysics.bond
    (tile left direction) (tile right direction.opposite)

instance (left : Role) (direction : Geometry.Direction 2) (right : Role) :
    Decidable (PositiveMatch left direction right) := by
  unfold PositiveMatch
  infer_instance

@[simp] theorem north_opposite : north.opposite = south := rfl

@[simp] theorem south_opposite : south.opposite = north := rfl

@[simp] theorem east_opposite : east.opposite = west := rfl

@[simp] theorem west_opposite : west.opposite = east := rfl

end T18

end Witness

end Tile


