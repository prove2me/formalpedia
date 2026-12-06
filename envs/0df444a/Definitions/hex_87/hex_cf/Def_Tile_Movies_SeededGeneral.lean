-- Prove2me | Definitions.hex_87.hex_cf.Def_Tile_Movies_SeededGeneral
-- name    : Tile_Movies_SeededGeneral
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:45:31.8119+00:00
-- url     : https://prove2.me/theorems/87cf68da-a113-4934-a947-ff9003a4adbb
-- title:
--   Tile.Movies.SeededGeneral
-- statement:
--   The complete finite-or-omega Window Movie Lemma.
--
--   Definition layer of module `Tile.Movies.SeededGeneral` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Movies/SeededGeneral.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_d1.hex_9e.Def_Tile_Movies_SeededOmegaSplice
import Definitions.hex_bf.hex_47.Def_Tile_Movies_SeededOmegaMixed

namespace Tile

namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A paper-facing assembly history from the fixed system seed.

The finite constructor retains the exact placement list and its
`PlacementRun`; the omega constructor retains a strict `Nat`-indexed run.
Keeping the witnesses, rather than only their result assemblies, is essential
because a window movie observes chronology. -/
inductive SeededSource (S : System d Label) where
  | finite (final : S.State) (placements : List S.Placement)
      (run : S.PlacementRun S.seedState placements final)
  | omega (run : S.OmegaSequence S.seedState)

namespace SeededSource

/-- The raw result observed at the end of a finite history or at the
pointwise-union limit of an omega history. -/
noncomputable def resultRaw (S : System d Label) : SeededSource S →
    RawAssembly d (GluePort Label)
  | .finite final _ _ => final.1
  | .omega run => run.limitRaw S

end SeededSource

/-- Complete time-zero-inclusive movie agreement for two finite-or-omega
histories.

The definition follows the exact source-kind split.  Finite/finite agreement
is equality of complete `SeededMovie`s; omega/omega agreement is cofinal prefix
agreement plus seed-event equality; a mixed case says the omega movie
eventually stabilizes to the translated finite movie.  In the omega-left case
the common mixed predicate is read in the right source's frame, hence the
reversed source order and translation `-translation`. -/
def SeededSourcesAgreeUpToTranslation (S : System d Label)
    (left right : SeededSource S) (window : Geometry.Window d)
    (translation : Geometry.Position d) : Prop :=
  match left, right with
  | .finite _ leftPlacements _, .finite _ rightPlacements _ =>
      seededMovieOf S leftPlacements window =
        (seededMovieOf S rightPlacements
          (window.translate translation)).translate (-translation)
  | .finite _ leftPlacements _, .omega rightRun =>
      MixedSeededMoviesAgreeUpToTranslation S leftPlacements window rightRun
        (window.translate translation) translation
  | .omega leftRun, .finite _ rightPlacements _ =>
      MixedSeededMoviesAgreeUpToTranslation S rightPlacements
        (window.translate translation) leftRun window (-translation)
  | .omega leftRun, .omega rightRun =>
      OmegaSeededMoviesAgreeUpToTranslation S leftRun rightRun window
        (window.translate translation) translation

end

end Movies

end Tile


