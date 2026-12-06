-- Prove2me | Definitions.hex_77.hex_db.Def_Tile_ATAM_Transitivity
-- name    : Tile_ATAM_Transitivity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:18:46.70621+00:00
-- url     : https://prove2.me/theorems/77db92cc-ed87-4bdb-a3ca-c22d41630a73
-- title:
--   Tile.ATAM.Transitivity
-- statement:
--   Transitivity of finite-or-omega production.
--
--   Definition layer of module `Tile.ATAM.Transitivity` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/ATAM/Transitivity.lean

import Definitions.hex_14.hex_22.Def_Tile_ATAM_Locality
import Definitions.hex_75.hex_72.Def_Tile_ATAM_Replay_part2
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic
import Definitions.hex_24.hex_7b.Def_Tile_ATAM_Terminal
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Exact local event carried by one source-facing step. -/
structure OneStepEvent (S : System d Label)
    (before after : S.State) where
  position : Geometry.Position d
  tile : TileType d (GluePort Label)
  canAttach : S.CanAttach before position tile
  after_eq : after = S.attachState before position tile canAttach

/-- Every one-step transition has event data. -/
theorem OneStep.event_nonempty (S : System d Label)
    {before after : S.State} (h : S.OneStep before after) :
    Nonempty (OneStepEvent S before after) := by
  rcases (S.oneStep_iff_exists_canAttach before after).mp h with
    ⟨p, tile, hattach, hafter⟩
  exact ⟨⟨p, tile, hattach, hafter⟩⟩

/-- Select the unique added cell and tile of a one-step transition. -/
noncomputable def OneStep.event (S : System d Label)
    {before after : S.State} (h : S.OneStep before after) :
    OneStepEvent S before after :=
  Classical.choice (h.event_nonempty S)

theorem OmegaSequence.state_mono (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    {m n : ℕ} (h : m ≤ n) :
    Configuration.IsSubconfiguration (run.state m).1 (run.state n).1 :=
  (run.toOmegaChain S).mono h

theorem OmegaSequence.initial_le_state (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial) (n : ℕ) :
    Configuration.IsSubconfiguration initial.1 (run.state n).1 := by
  have hmono := run.state_mono S (Nat.zero_le n)
  rw [run.start] at hmono
  exact hmono

namespace OmegaDovetail

variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))

namespace Cursor

end Cursor

end OmegaDovetail

end System

end ATAM

end Tile


