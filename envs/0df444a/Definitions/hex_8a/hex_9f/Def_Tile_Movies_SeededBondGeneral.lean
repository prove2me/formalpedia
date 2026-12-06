-- Prove2me | Definitions.hex_8a.hex_9f.Def_Tile_Movies_SeededBondGeneral
-- name    : Tile_Movies_SeededBondGeneral
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:52:54.728651+00:00
-- url     : https://prove2.me/theorems/8a9f38b0-623c-4f47-8207-4cc05b4b4d76
-- title:
--   Tile.Movies.SeededBondGeneral
-- statement:
--   Corollary 3.4 without seed-boundary clearance.
--
--   Definition layer of module `Tile.Movies.SeededBondGeneral` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Movies/SeededBondGeneral.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_6d.hex_15.Def_Tile_Movies_BondGeneral

namespace Tile

namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A positive mate of `event` among a finite set of time-zero seed events. -/
def SeedMate (glue : GluePhysics Label) (seedSet : Finset (Event d Label))
    (event : Event d Label) : Prop :=
  0 < glue.strength event.label ∧
    ∃ mate ∈ seedSet, mate.source = event.face.neighbor ∧
      mate.direction = event.direction.opposite ∧ mate.label = event.label

/-- The time-zero seed glues on a window that eventually form positive bonds
in `final`: the seed part of the bond-forming submovie. -/
noncomputable def bondedSeedEvents (S : System d Label)
    (final : RawAssembly d (GluePort Label)) (window : Geometry.Window d) :
    Finset (Event d Label) :=
  (seedEvents S.seed S.seed_finite window).filter
    (fun event => eventuallyBondedB S.glue final event = true)

/-- Agreement of the seeded bond-forming submovies of two staged histories:
the bonded time-zero seed glues agree after translation, and the bonded
placement batches have the same finite prefixes after translation. -/
structure SeededBondAgree {S : System d Label} (left right : StagedHistory S)
    (window : Geometry.Window d) (translation : Geometry.Position d) :
    Prop where
  seed : ∀ x : Event d Label,
    x.translate (-translation) ∈ bondedSeedEvents S left.limitRaw window ↔
      x ∈ bondedSeedEvents S right.limitRaw (window.translate translation)
  placements : BondPrefixesAgree left right window
    (window.translate translation) translation

/-- Seeded bond-forming submovie agreement for finite-or-omega histories. -/
def SeededBondMoviesAgreeUpToTranslation (S : System d Label)
    (left right : SeededSource S) (window : Geometry.Window d)
    (translation : Geometry.Position d) : Prop :=
  SeededBondAgree left.staged right.staged window translation

end

end Movies

end Tile


