-- Prove2me | Definitions.hex_c1.hex_2e.Def_Tile_Movies_OmegaSplice
-- name    : Tile_Movies_OmegaSplice
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:28:57.436153+00:00
-- url     : https://prove2.me/theorems/c12eaff5-e518-42ac-9367-0ddc50098636
-- title:
--   Tile.Movies.OmegaSplice
-- statement:
--   Finite splice blocks between synchronized omega stages.
--
--   Definition layer of module `Tile.Movies.OmegaSplice` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Movies/OmegaSplice.lean

import Definitions.hex_c3.hex_09.Def_Tile_ATAM_FiniteBlockChain
import Definitions.hex_20.hex_4f.Def_Tile_Movies_OmegaTrace
import Definitions.hex_15.hex_2d.Def_Tile_Movies_Splice

namespace Tile

namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*}

variable [DecidableEq Label]

namespace OmegaSynchronization

variable (S : System d Label)
  (left right : S.OmegaSequence S.seedState)
  (leftWindow rightWindow : Geometry.Window d)
  (translation : Geometry.Position d)

/-- Inverse-frame form of a synchronized stage's stored movie equality. -/
theorem Stage.movies_eq_inverse
    (stage : Stage S left right leftWindow rightWindow translation) :
    omegaMoviePrefix S left leftWindow stage.leftIndex =
      translate (-translation)
        (omegaMoviePrefix S right rightWindow stage.rightIndex) := by
  have hinverse := congrArg (translate (-translation)) stage.movies_eq
  simpa using hinverse.symm

/-- The source placements consumed between two monotone synchronized stages
form an exact finite run on the left. -/
theorem Stage.leftSegment_isRun
    (earlier later : Stage S left right leftWindow rightWindow translation)
    (hindex : earlier.leftIndex ≤ later.leftIndex) :
    S.PlacementRun (left.state earlier.leftIndex)
      (omegaPlacementSegment S left earlier.leftIndex
        (later.leftIndex - earlier.leftIndex))
      (left.state later.leftIndex) :=
  omegaPlacementSegment_to_isRun S left hindex

/-- The source placements consumed between two monotone synchronized stages
form an exact finite run on the right. -/
theorem Stage.rightSegment_isRun
    (earlier later : Stage S left right leftWindow rightWindow translation)
    (hindex : earlier.rightIndex ≤ later.rightIndex) :
    S.PlacementRun (right.state earlier.rightIndex)
      (omegaPlacementSegment S right earlier.rightIndex
        (later.rightIndex - earlier.rightIndex))
      (right.state later.rightIndex) :=
  omegaPlacementSegment_to_isRun S right hindex

/-- A legal hybrid state attached to one stage of the productive movie
synchronization.  Keeping the raw-assembly equation in the cursor prevents
later scheduler arguments from silently replacing the constructed assembly
by an unverified pointwise picture. -/
structure HybridCursor
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (n : ℕ) where
  state : S.State
  raw_eq : state.1 = hybridRaw leftWindow translation
    (left.state (stages S left right leftWindow
      (leftWindow.translate translation) translation hagrees n).leftIndex).1
    (right.state (stages S left right leftWindow
      (leftWindow.translate translation) translation hagrees n).rightIndex).1

/-- The empty synchronized prefixes yield the anchored seed hybrid.  The two
shore hypotheses apply to the whole seed, so this remains valid for finite
multi-tile seeds and does not smuggle in a singleton-seed assumption. -/
def HybridCursor.initial
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseedLeft : S.seed.support ⊆ leftWindow.shore false)
    (hseedRight : S.seed.support ⊆
      (leftWindow.translate translation).shore false) :
    HybridCursor S left right leftWindow translation hagrees 0 where
  state := S.seedState
  raw_eq := by
    rw [stages_zero]
    change S.seed = hybridRaw leftWindow translation
      (left.state 0).1 (right.state 0).1
    rw [left.start, right.start]
    exact (hybridRaw_seed leftWindow translation S.seed hseedLeft
      hseedRight).symm

/-- A cursor successor records both the next stage-accurate hybrid and the
finite legal production block that reaches it.  The block may be empty;
strict omega production is obtained only after empty blocks are compressed. -/
structure HybridSuccessor
    {hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation}
    {n : ℕ} (cursor : HybridCursor S left right leftWindow translation
      hagrees n) where
  next : HybridCursor S left right leftWindow translation hagrees (n + 1)
  produces : S.FiniteProduces cursor.state next.state

end OmegaSynchronization

end

end Movies

end Tile


