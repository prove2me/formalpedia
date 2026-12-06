-- Prove2me | Definitions.hex_79.hex_07.Def_Tile_Model_Dynamics_part2
-- name    : Tile_Model_Dynamics_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-21T23:59:20.598153+00:00
-- url     : https://prove2.me/theorems/79076b15-6e96-48a5-89ef-fc80584f16e2
-- title:
--   Tile.Model.Dynamics (part 2)
-- statement:
--   Model-neutral transition systems.
--
--   Second part of the definition layer of module `Tile.Model.Dynamics` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`. The first part, `Tile_Model_Dynamics`, was published with the MRW20 layer and holds the declarations of this module that MRW20 needed; this part adds, verbatim and in source order, the definitions, structures, instances and definition-supporting lemmas of the module that the paper-1 nodes need and the first part does not contain. It imports the first part and declares none of its names. The remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Model/Dynamics.lean

import Definitions.hex_fe.hex_bb.Def_Tile_Model_Dynamics
import Mathlib.Logic.Relation

namespace Tile

namespace Model

namespace Dynamics

/-- A state with no outgoing transition. -/
def Terminal {State : Type*} (M : Dynamics State) (s : State) : Prop :=
  ∀ s', ¬M.step s s'

namespace OmegaRun

end OmegaRun

end Dynamics

end Model

end Tile


