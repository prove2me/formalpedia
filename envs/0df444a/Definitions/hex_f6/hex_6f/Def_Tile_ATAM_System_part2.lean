-- Prove2me | Definitions.hex_f6.hex_6f.Def_Tile_ATAM_System_part2
-- name    : Tile_ATAM_System_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:07:20.17175+00:00
-- url     : https://prove2.me/theorems/f66fd9c2-b6d9-447e-b9ae-96f7f776aff1
-- title:
--   Tile.ATAM.System (part 2)
-- statement:
--   Standard abstract Tile Assembly Systems.
--
--   Second part of the definition layer of module `Tile.ATAM.System` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`. The first part, `Tile_ATAM_System`, was published with the MRW20 layer and holds the declarations of this module that MRW20 needed; this part adds, verbatim and in source order, the definitions, structures, instances and definition-supporting lemmas of the module that the paper-1 nodes need and the first part does not contain. It imports the first part and declares none of its names. The remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/ATAM/System.lean

import Definitions.hex_8a.hex_66.Def_Tile_ATAM_System
import Definitions.hex_55.hex_2a.Def_Tile_ATAM_Binding_part2
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Definitions.hex_d7.hex_3e.Def_Tile_Geometry_Reachability_part2
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Definitions.hex_79.hex_07.Def_Tile_Model_Dynamics_part2
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Exact local/global normal form for the paper's stable one-tile relation. -/
theorem oneStep_iff_exists_canAttach (S : System d Label)
    (before after : S.State) :
    S.OneStep before after ↔
      ∃ p tile, ∃ h : S.CanAttach before p tile,
        after = S.attachState before p tile h := by
  constructor
  · intro hstep
    rcases hstep with ⟨p, tile, htile, hfree, hafter⟩
    have hstrength :
        S.temperature ≤ attachmentStrength S.glue.interactionLaw before.1 p tile := by
      apply (stable_place_iff_attachmentStrength
        before.2.2.2 before.2.2.1.nonempty hfree).mp
      rw [← hafter]
      exact after.2.2.2
    let hattach : S.CanAttach before p tile := ⟨htile, hfree, hstrength⟩
    refine ⟨p, tile, hattach, ?_⟩
    apply Subtype.ext
    rw [S.attachState_val before p tile hattach]
    exact hafter
  · rintro ⟨p, tile, hattach, rfl⟩
    exact S.canAttach_oneStep before p tile hattach

end System

end ATAM

end Tile


