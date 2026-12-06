-- Prove2me | Definitions.hex_df.hex_37.Def_Tile_Model_Interaction
-- name    : Tile_Model_Interaction
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:08:41.252468+00:00
-- url     : https://prove2.me/theorems/df370e21-b371-4b25-a164-e7f7e7f06fce
-- title:
--   Tile.Model.Interaction
-- statement:
--   Symmetric local interaction laws.
--
--   Definition layer of module `Tile.Model.Interaction` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/Model/Interaction.lean

import Mathlib.Data.Nat.Basic

namespace Tile

namespace Model

universe u

/-- A nonnegative, symmetric strength assigned to two abutting port states. -/
structure InteractionLaw (PortState : Type u) where
  strength : PortState → PortState → ℕ
  symmetric : ∀ a b, strength a b = strength b a

end Model

end Tile


