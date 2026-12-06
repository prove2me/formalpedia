-- Prove2me | Definitions.hex_bb.hex_3d.Def_Tile_ATAM_System_part3
-- name    : Tile_ATAM_System_part3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:27:39.586829+00:00
-- url     : https://prove2.me/theorems/bb3d8711-9e77-4a94-a3de-dad522a41a32
-- title:
--   Tile.ATAM.System (part 3)
-- statement:
--   Standard abstract Tile Assembly Systems.
--
--   Part 3 of the definition layer of module `Tile.ATAM.System` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/System.lean

import Definitions.hex_f6.hex_6f.Def_Tile_ATAM_System_part2
import Definitions.hex_b7.hex_52.Def_Tile_Model_Dynamics_part3
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

theorem seed_finitelyProduces_self (S : System d Label) :
    S.FiniteProduces S.seedState S.seedState :=
  S.dynamics.produces_refl S.seedState

/-- Every source-facing global one-step satisfies the local threshold test at
its unique added cell. -/
theorem OneStep.exists_canAttach (S : System d Label)
    {before after : S.State} (h : S.OneStep before after) :
    ∃ p tile, S.CanAttach before p tile := by
  rcases h with ⟨p, tile, htile, hfree, hafter⟩
  refine ⟨p, tile, htile, hfree, ?_⟩
  apply (stable_place_iff_attachmentStrength
    before.2.2.2 before.2.2.1.nonempty hfree).mp
  rw [← hafter]
  exact after.2.2.2

end System

end ATAM

end Tile


