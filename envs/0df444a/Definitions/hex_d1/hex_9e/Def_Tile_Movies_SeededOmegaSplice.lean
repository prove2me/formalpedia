-- Prove2me | Definitions.hex_d1.hex_9e.Def_Tile_Movies_SeededOmegaSplice
-- name    : Tile_Movies_SeededOmegaSplice
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:34:57.185715+00:00
-- url     : https://prove2.me/theorems/d19eefa9-fe5b-4c3d-b19a-d50be6f1ed98
-- title:
--   Tile.Movies.SeededOmegaSplice
-- statement:
--   Time-zero-inclusive omega Window Movie splicing.
--
--   Definition layer of module `Tile.Movies.SeededOmegaSplice` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Movies/SeededOmegaSplice.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_1d.hex_25.Def_Tile_Movies_SeededSplice
import Definitions.hex_c1.hex_2e.Def_Tile_Movies_OmegaSplice

namespace Tile

namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*}

variable [DecidableEq Label]

/-- Complete agreement of two omega window observations up to one
translation, including time zero.  The `placements_agree` field states that
translating any finite compressed movie prefix of the left source gives
exactly a finite prefix of the right source and conversely; the `seed_eq`
field states that the unordered time-zero seed events of the left window are
exactly the inversely translated seed events of the right window.  Keeping
the seed component as a `Finset` equality invents no chronology among
distinct seed tiles. -/
structure OmegaSeededMoviesAgreeUpToTranslation (S : System d Label)
    {leftInitial rightInitial : S.State}
    (left : S.OmegaSequence leftInitial)
    (right : S.OmegaSequence rightInitial)
    (leftWindow rightWindow : Geometry.Window d)
    (translation : Geometry.Position d) : Prop where
  /-- Chronological component: extensional prefix agreement of the two
  compressed placement movies under `translation`. -/
  placements_agree : OmegaMoviesAgreeUpToTranslation S left right leftWindow
    rightWindow translation
  /-- Time-zero component: translated equality of the two unordered
  seed-event `Finset`s. -/
  seed_eq : seedEvents S.seed S.seed_finite leftWindow =
    (seedEvents S.seed S.seed_finite rightWindow).image
      (Event.translate (-translation))

/-- Filtering two aligned finite movie prefixes against the two final
assemblies of complete equal seeded movies preserves their translated
equality.  Eventual bond status of every prefix event is decided by the
seeded movie-internal mate test on the complete observations, so a mate that
occurs in the seed snapshot or after the selected prefix is never lost, and
no seed-bond clearance is assumed. -/
theorem bondTrace_seededMoviePrefix_eq_translate
    (S : System d Label) {leftFinal rightFinal : S.State}
    {leftPlacements rightPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (leftWindow rightWindow : Geometry.Window d)
    (v : Geometry.Position d)
    (leftPrefix rightPrefix : List (Batch d Label))
    (hrightPrefix : rightPrefix <+: movieOf rightPlacements rightWindow)
    (hmovie : seededMovieOf S leftPlacements leftWindow =
      (seededMovieOf S rightPlacements rightWindow).translate v)
    (hprefix : leftPrefix = translate v rightPrefix) :
    bondTrace S.glue leftFinal.1 leftPrefix =
      translate v (bondTrace S.glue rightFinal.1 rightPrefix) := by
  rw [hprefix]
  apply bondTrace_eq_translate_of_eventuallyBonded_iff
  intro batch hbatch event hevent
  have hplacements : movieOf leftPlacements leftWindow =
      Movies.translate v (movieOf rightPlacements rightWindow) :=
    congrArg SeededMovie.placements hmovie
  have hrightBatch : batch ∈ movieOf rightPlacements rightWindow :=
    hrightPrefix.sublist.subset hbatch
  have hleftBatch : batch.translate v ∈
      movieOf leftPlacements leftWindow := by
    rw [hplacements]
    unfold Movies.translate
    exact List.mem_map.mpr ⟨batch, hrightBatch, rfl⟩
  have hleftEvent : event.translate v ∈ (batch.translate v).events := by
    rw [Batch.translate_events]
    exact List.mem_map.mpr ⟨event, hevent, rfl⟩
  calc
    EventuallyBonded S.glue leftFinal.1 (event.translate v) ↔
        (seededMovieOf S leftPlacements leftWindow).HasMateEvent S.glue
          (event.translate v) :=
      eventuallyBonded_iff_seededMovie_hasMateEvent S leftRun leftWindow
        hleftBatch hleftEvent
    _ ↔ ((seededMovieOf S rightPlacements rightWindow).translate v).HasMateEvent
        S.glue (event.translate v) := by rw [hmovie]
    _ ↔ (seededMovieOf S rightPlacements rightWindow).HasMateEvent S.glue
        event := SeededMovie.hasMateEvent_translate_iff S.glue v _ event
    _ ↔ EventuallyBonded S.glue rightFinal.1 event :=
      (eventuallyBonded_iff_seededMovie_hasMateEvent S rightRun rightWindow
        hrightBatch hevent).symm

namespace OmegaSynchronization

variable (S : System d Label)
  (left right : S.OmegaSequence S.seedState)
  (leftWindow rightWindow : Geometry.Window d)
  (translation : Geometry.Position d)

/-- At every synchronized stage, the two complete finite seeded movies are
equal up to the inverse translation.  The unordered seed components agree by
the time-zero hypothesis, and the chronological components agree by the
stage's stored compressed-movie equality. -/
theorem Stage.seededMovie_eq
    (stage : Stage S left right leftWindow rightWindow translation)
    (hseed : seedEvents S.seed S.seed_finite leftWindow =
      (seedEvents S.seed S.seed_finite rightWindow).image
        (Event.translate (-translation))) :
    seededMovieOf S (omegaPlacementPrefix S left stage.leftIndex) leftWindow =
      (seededMovieOf S (omegaPlacementPrefix S right stage.rightIndex)
        rightWindow).translate (-translation) := by
  refine SeededMovie.ext ?_ ?_
  · rw [SeededMovie.translate_seed]
    exact hseed
  · rw [SeededMovie.translate_placements]
    exact stage.movies_eq_inverse S left right leftWindow rightWindow
      translation

/-- Full bond movies at a synchronized stage agree after filtering against
that stage's two final source assemblies.  Unlike the clear-based version,
positive boundary bonds owned by seed tiles are permitted: their mates are
matched inside the equal complete seeded movies. -/
theorem Stage.seededFullBondMovie_eq
    (stage : Stage S left right leftWindow rightWindow translation)
    (hseed : seedEvents S.seed S.seed_finite leftWindow =
      (seedEvents S.seed S.seed_finite rightWindow).image
        (Event.translate (-translation))) :
    bondMovieOf S.glue (left.state stage.leftIndex).1 leftWindow
        (omegaPlacementPrefix S left stage.leftIndex) =
      translate (-translation)
        (bondMovieOf S.glue (right.state stage.rightIndex).1 rightWindow
          (omegaPlacementPrefix S right stage.rightIndex)) := by
  rw [bondMovieOf_eq_bondTrace_movieOf, bondMovieOf_eq_bondTrace_movieOf]
  exact bondTrace_seededMovieOf_eq_translate S
    (omegaPlacementPrefix_isRun S left stage.leftIndex)
    (omegaPlacementPrefix_isRun S right stage.rightIndex)
    leftWindow rightWindow (-translation)
    (stage.seededMovie_eq S left right leftWindow rightWindow translation
      hseed)

/-- Bond filtering of an earlier synchronized prefix remains aligned when it
is evaluated against the later stage's final assemblies.  This is the prefix
-at-later-final filtering step: it applies the seeded mate theorem to
the later complete seeded movies, so a mate born between the two stages, or
exposed by the seed itself, still witnesses the earlier prefix bond. -/
theorem Stage.seededPrefixBondMovie_eq_atLater
    (earlier later : Stage S left right leftWindow rightWindow translation)
    (hright : earlier.rightIndex ≤ later.rightIndex)
    (hseed : seedEvents S.seed S.seed_finite leftWindow =
      (seedEvents S.seed S.seed_finite rightWindow).image
        (Event.translate (-translation))) :
    bondMovieOf S.glue (left.state later.leftIndex).1 leftWindow
        (omegaPlacementPrefix S left earlier.leftIndex) =
      translate (-translation)
        (bondMovieOf S.glue (right.state later.rightIndex).1 rightWindow
          (omegaPlacementPrefix S right earlier.rightIndex)) := by
  rw [bondMovieOf_eq_bondTrace_movieOf, bondMovieOf_eq_bondTrace_movieOf]
  apply bondTrace_seededMoviePrefix_eq_translate S
    (omegaPlacementPrefix_isRun S left later.leftIndex)
    (omegaPlacementPrefix_isRun S right later.rightIndex)
    leftWindow rightWindow (-translation)
    (omegaMoviePrefix S left leftWindow earlier.leftIndex)
    (omegaMoviePrefix S right rightWindow earlier.rightIndex)
  · exact omegaMoviePrefix_mono S right rightWindow hright
  · exact later.seededMovie_eq S left right leftWindow rightWindow translation
      hseed
  · exact earlier.movies_eq_inverse S left right leftWindow rightWindow
      translation

/-- Cancelling the already processed bond-movie prefix leaves aligned bond
movies for the two source segments consumed by one finite splice block.  Both
the full and the prefix equality are filtered against the same later final
assemblies, so left cancellation in the append decomposition is exact. -/
theorem Stage.seededSegmentBondMovie_eq
    (earlier later : Stage S left right leftWindow rightWindow translation)
    (hleft : earlier.leftIndex ≤ later.leftIndex)
    (hright : earlier.rightIndex ≤ later.rightIndex)
    (hseed : seedEvents S.seed S.seed_finite leftWindow =
      (seedEvents S.seed S.seed_finite rightWindow).image
        (Event.translate (-translation))) :
    bondMovieOf S.glue (left.state later.leftIndex).1 leftWindow
        (omegaPlacementSegment S left earlier.leftIndex
          (later.leftIndex - earlier.leftIndex)) =
      translate (-translation)
        (bondMovieOf S.glue (right.state later.rightIndex).1 rightWindow
          (omegaPlacementSegment S right earlier.rightIndex
            (later.rightIndex - earlier.rightIndex))) := by
  have hleftSplit := omegaPlacementPrefix_eq_append_segment_of_le S left hleft
  have hrightSplit := omegaPlacementPrefix_eq_append_segment_of_le S right
    hright
  have hfull := later.seededFullBondMovie_eq S left right leftWindow
    rightWindow translation hseed
  have hprefix := earlier.seededPrefixBondMovie_eq_atLater S left right
    leftWindow rightWindow translation later hright hseed
  rw [hleftSplit, hrightSplit] at hfull
  simp only [bondMovieOf, List.filterMap_append, translate, List.map_append]
    at hfull hprefix
  rw [hprefix] at hfull
  have hsegments := List.append_right_injective _ hfull
  simpa [bondMovieOf, translate] using hsegments

/-- One monotone synchronized stage pair extends its current hybrid to the
next exact source hybrid through `finiteSplice_from_with_seedInterface`.
The global and remaining bond-movie invariants come from the seeded full and
segment equalities, both seed-endpoint matches come from the complete seeded
movie equality at the later stage, and the two transfer builders persist
matched seed tiles because every omega stage contains the anchored seed by
`OmegaSequence.initial_le_state`. -/
theorem Stage.seededFiniteSplice_to
    (earlier later : Stage S left right leftWindow
      (leftWindow.translate translation) translation)
    (hleft : earlier.leftIndex ≤ later.leftIndex)
    (hright : earlier.rightIndex ≤ later.rightIndex)
    (hseed : seedEvents S.seed S.seed_finite leftWindow =
      (seedEvents S.seed S.seed_finite
        (leftWindow.translate translation)).image
          (Event.translate (-translation)))
    {hybrid : S.State}
    (hhybrid : hybrid.1 = hybridRaw leftWindow translation
      (left.state earlier.leftIndex).1
      (right.state earlier.rightIndex).1) :
    ∃ finish : S.State,
      S.FiniteProduces hybrid finish ∧
        finish.1 = hybridRaw leftWindow translation
          (left.state later.leftIndex).1
          (right.state later.rightIndex).1 := by
  let leftOriginal := omegaPlacementPrefix_isRun S left later.leftIndex
  let rightOriginal := omegaPlacementPrefix_isRun S right later.rightIndex
  let leftSuffix := earlier.leftSegment_isRun S left right leftWindow
    (leftWindow.translate translation) translation later hleft
  let rightSuffix := earlier.rightSegment_isRun S left right leftWindow
    (leftWindow.translate translation) translation later hright
  have hseededLater := later.seededMovie_eq S left right leftWindow
    (leftWindow.translate translation) translation hseed
  have hglobal := bondMovieOf_eq_normalized_of_seededMovie_eq S leftWindow
    translation leftOriginal rightOriginal hseededLater
  have hremaining := earlier.seededSegmentBondMovie_eq S left right leftWindow
    (leftWindow.translate translation) translation later hleft hright hseed
  have hmatchLeft : SeedEndpointMatch S leftWindow translation
      (left.state later.leftIndex) :=
    seedEndpointMatch_of_seedEvents_eq S leftWindow translation
      (left.state later.leftIndex) hseed
  have hmatchRight : SeedEndpointMatch S (leftWindow.translate translation)
      (-translation) (right.state later.rightIndex) :=
    seedEndpointMatch_of_seedEvents_eq S (leftWindow.translate translation)
      (-translation) (right.state later.rightIndex) (by
        have hinverse := seedEvents_image_translate_symm S.seed S.seed_finite
          leftWindow (leftWindow.translate translation) translation hseed
        simpa using hinverse)
  exact finiteSplice_from_with_seedInterface S leftWindow translation
    leftOriginal rightOriginal leftSuffix rightSuffix hglobal hremaining
    hmatchLeft hmatchRight
    (fun {_} hsub => seedEndpointTransfer_of_targetSeed S leftWindow
      translation (left.state later.leftIndex) _ hsub)
    (fun {_} hsub => seedEndpointTransfer_of_targetSeed S
      (leftWindow.translate translation) (-translation)
      (right.state later.rightIndex) _ hsub)
    (left.initial_le_state S earlier.leftIndex)
    (right.initial_le_state S earlier.rightIndex) hhybrid

/-- Advance one synchronized round by the seeded finite splice block.  The
time-zero `Finset` equality replaces the two limit clearance hypotheses of
the clear-based `HybridCursor.advance`; choice selects only a witness already
certified by `Stage.seededFiniteSplice_to`. -/
noncomputable def HybridCursor.seededAdvance
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseed : seedEvents S.seed S.seed_finite leftWindow =
      (seedEvents S.seed S.seed_finite
        (leftWindow.translate translation)).image
          (Event.translate (-translation)))
    {n : ℕ}
    (cursor : HybridCursor S left right leftWindow translation hagrees n) :
    HybridSuccessor S left right leftWindow translation cursor := by
  let earlier := stages S left right leftWindow
    (leftWindow.translate translation) translation hagrees n
  let later := stages S left right leftWindow
    (leftWindow.translate translation) translation hagrees (n + 1)
  have hleft : earlier.leftIndex ≤ later.leftIndex := by
    exact (Nat.le_succ earlier.leftIndex).trans (by
      simpa [earlier, later] using
        stages_leftIndex_succ_lower S left right leftWindow
          (leftWindow.translate translation) translation hagrees n)
  have hright : earlier.rightIndex ≤ later.rightIndex := by
    exact (Nat.le_succ earlier.rightIndex).trans (by
      simpa [earlier, later] using
        stages_rightIndex_succ_lower S left right leftWindow
          (leftWindow.translate translation) translation hagrees n)
  let witness := earlier.seededFiniteSplice_to S left right leftWindow
    translation later hleft hright hseed cursor.raw_eq
  let finish := Classical.choose witness
  have hspec := Classical.choose_spec witness
  exact ⟨⟨finish, by simpa [finish, earlier, later] using hspec.2⟩,
    by simpa [finish] using hspec.1⟩

/-- The recursively selected legal hybrid cursor of the seeded construction
at synchronization round `n`.  Round zero is the anchored seed hybrid, which
requires only the two whole-seed shore hypotheses; every later round is one
seeded finite splice block. -/
noncomputable def seededHybridCursors
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseed : seedEvents S.seed S.seed_finite leftWindow =
      (seedEvents S.seed S.seed_finite
        (leftWindow.translate translation)).image
          (Event.translate (-translation)))
    (hseedLeft : S.seed.support ⊆ leftWindow.shore false)
    (hseedRight : S.seed.support ⊆
      (leftWindow.translate translation).shore false) :
    (n : ℕ) → HybridCursor S left right leftWindow translation hagrees n
  | 0 => HybridCursor.initial S left right leftWindow translation hagrees
      hseedLeft hseedRight
  | n + 1 => (HybridCursor.seededAdvance S left right leftWindow translation
      hagrees hseed
      (seededHybridCursors hagrees hseed hseedLeft hseedRight n)).next

/-- Consecutive seeded hybrid boundaries are connected by the exact finite
splice block stored by their recursive construction. -/
theorem seededHybridCursors_finiteProduces_succ
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseed : seedEvents S.seed S.seed_finite leftWindow =
      (seedEvents S.seed S.seed_finite
        (leftWindow.translate translation)).image
          (Event.translate (-translation)))
    (hseedLeft : S.seed.support ⊆ leftWindow.shore false)
    (hseedRight : S.seed.support ⊆
      (leftWindow.translate translation).shore false) (n : ℕ) :
    S.FiniteProduces
      (seededHybridCursors S left right leftWindow translation hagrees hseed
        hseedLeft hseedRight n).state
      (seededHybridCursors S left right leftWindow translation hagrees hseed
        hseedLeft hseedRight (n + 1)).state := by
  rw [seededHybridCursors]
  exact (HybridCursor.seededAdvance S left right leftWindow translation
    hagrees hseed
    (seededHybridCursors S left right leftWindow translation hagrees hseed
      hseedLeft hseedRight n)).produces

/-- Forget the legal-state packaging of the seeded hybrids and retain their
immutable raw-assembly chain.  Monotonicity is derived from each finite
splice block, not postulated from the pointwise hybrid formula. -/
noncomputable def seededHybridCursorChain
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseed : seedEvents S.seed S.seed_finite leftWindow =
      (seedEvents S.seed S.seed_finite
        (leftWindow.translate translation)).image
          (Event.translate (-translation)))
    (hseedLeft : S.seed.support ⊆ leftWindow.shore false)
    (hseedRight : S.seed.support ⊆
      (leftWindow.translate translation).shore false) :
    Configuration.OmegaChain (Geometry.Position d)
      (TileType d (GluePort Label)) where
  state n := (seededHybridCursors S left right leftWindow translation hagrees
    hseed hseedLeft hseedRight n).state.1
  mono_succ n := System.FiniteProduces.isSubconfiguration S
    (seededHybridCursors_finiteProduces_succ S left right leftWindow
      translation hagrees hseed hseedLeft hseedRight n)

/-- The seeded hybrid cursors, retaining their finite legal production
blocks, form a generic finite-block chain from the system seed.  This is the
input of the empty-round compressor. -/
noncomputable def seededHybridBlockChain
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      (leftWindow.translate translation) translation)
    (hseed : seedEvents S.seed S.seed_finite leftWindow =
      (seedEvents S.seed S.seed_finite
        (leftWindow.translate translation)).image
          (Event.translate (-translation)))
    (hseedLeft : S.seed.support ⊆ leftWindow.shore false)
    (hseedRight : S.seed.support ⊆
      (leftWindow.translate translation).shore false) :
    S.FiniteBlockChain S.seedState where
  boundary n := (seededHybridCursors S left right leftWindow translation
    hagrees hseed hseedLeft hseedRight n).state
  boundary_zero := by
    change (HybridCursor.initial S left right leftWindow translation hagrees
      hseedLeft hseedRight).state = S.seedState
    rfl
  block n := seededHybridCursors_finiteProduces_succ S left right leftWindow
    translation hagrees hseed hseedLeft hseedRight n

end OmegaSynchronization

end

end Movies

end Tile


