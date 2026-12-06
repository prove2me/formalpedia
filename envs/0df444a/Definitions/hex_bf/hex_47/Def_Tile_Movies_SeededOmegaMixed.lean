-- Prove2me | Definitions.hex_bf.hex_47.Def_Tile_Movies_SeededOmegaMixed
-- name    : Tile_Movies_SeededOmegaMixed
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:39:05.980806+00:00
-- url     : https://prove2.me/theorems/bf47b439-9265-4f7f-ad33-2ecbf94fcd17
-- title:
--   Tile.Movies.SeededOmegaMixed
-- statement:
--   Time-zero-inclusive mixed finite/omega Window Movie Lemmas.
--
--   Definition layer of module `Tile.Movies.SeededOmegaMixed` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Movies/SeededOmegaMixed.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_1d.hex_25.Def_Tile_Movies_SeededSplice
import Definitions.hex_71.hex_0c.Def_Tile_Movies_OmegaMixed

namespace Tile

namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*}

variable [DecidableEq Label]

/-- Complete time-zero-inclusive agreement between one finite and one omega
window observation.  Parameters follow the order finite history, finite
window, omega history, omega window, and the translation carrying the finite
window onto the omega window.  The `movie_eventually_eq` field says every
sufficiently late omega stage shows exactly the translated finite movie; the
omega assembly may still grow forever away from its window.  The `seed_eq`
field identifies the unordered time-zero seed events of the finite window
with the inversely translated seed events of the omega window; it is a
`Finset` equality, so no chronology among seed tiles is invented.  Both mixed
orientations instantiate this one relation. -/
structure MixedSeededMoviesAgreeUpToTranslation (S : System d Label)
    (finitePlacements : List S.Placement)
    (finiteWindow : Geometry.Window d)
    {omegaInitial : S.State}
    (omegaRun : S.OmegaSequence omegaInitial)
    (omegaWindow : Geometry.Window d)
    (translation : Geometry.Position d) : Prop where
  /-- Chronological component: the compressed omega movie is eventually
  exactly the translated finite movie. -/
  movie_eventually_eq : OmegaMovieEventuallyEq S omegaRun omegaWindow
    (translate translation (movieOf finitePlacements finiteWindow))
  /-- Time-zero component: inversely translated equality of the two
  unordered seed-event `Finset`s. -/
  seed_eq : seedEvents S.seed S.seed_finite finiteWindow =
    (seedEvents S.seed S.seed_finite omegaWindow).image
      (Event.translate (-translation))

/-- A complete `seededMovieOf` equality is exactly the conjunction of its
unordered seed-event component and its chronological movie component.  This
is the assembly step shared by both mixed orientations. -/
theorem seededMovieOf_eq_translate_of_components
    (S : System d Label)
    (leftPlacements rightPlacements : List S.Placement)
    (leftWindow rightWindow : Geometry.Window d)
    (v : Geometry.Position d)
    (hseed : seedEvents S.seed S.seed_finite leftWindow =
      (seedEvents S.seed S.seed_finite rightWindow).image
        (Event.translate v))
    (hplacements : movieOf leftPlacements leftWindow =
      translate v (movieOf rightPlacements rightWindow)) :
    seededMovieOf S leftPlacements leftWindow =
      (seededMovieOf S rightPlacements rightWindow).translate v := by
  refine SeededMovie.ext ?_ ?_
  · rw [SeededMovie.translate_seed]
    exact hseed
  · rw [SeededMovie.translate_placements]
    exact hplacements

/-- At a stabilized right stage, the complete finite seeded observation of
the left source equals the inversely translated seeded observation of the
omega source's placement prefix.  The seed components agree by hypothesis and
the chronological components agree by stabilization. -/
theorem finiteLeftOmegaRight_seededMovie_eq
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftPlacements : List S.Placement}
    (right : S.OmegaSequence S.seedState) (rightIndex : ℕ)
    (hseed : seedEvents S.seed S.seed_finite window =
      (seedEvents S.seed S.seed_finite (window.translate translation)).image
        (Event.translate (-translation)))
    (hmovie : omegaMoviePrefix S right (window.translate translation)
        rightIndex = translate translation (movieOf leftPlacements window)) :
    seededMovieOf S leftPlacements window =
      (seededMovieOf S (omegaPlacementPrefix S right rightIndex)
        (window.translate translation)).translate (-translation) := by
  have hinverse : movieOf leftPlacements window =
      translate (-translation)
        (omegaMoviePrefix S right (window.translate translation)
          rightIndex) := by
    have h := congrArg (translate (-translation)) hmovie
    simpa using h.symm
  exact seededMovieOf_eq_translate_of_components S leftPlacements
    (omegaPlacementPrefix S right rightIndex) window
    (window.translate translation) (-translation) hseed hinverse

/-- Every post-stabilization mixed target with the complete finite left
shore and a finite right omega stage is finitely produced from the seed.
Both time-zero endpoint matches come from the one complete seeded equality,
and both current states are the seed itself. -/
theorem exists_finiteLeftOmegaRight_seededTarget
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal : S.State} {leftPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (right : S.OmegaSequence S.seedState) (start n : ℕ)
    (hstable : ∀ k, start ≤ k →
      omegaMoviePrefix S right (window.translate translation) k =
        translate translation (movieOf leftPlacements window))
    (hseed : seedEvents S.seed S.seed_finite window =
      (seedEvents S.seed S.seed_finite (window.translate translation)).image
        (Event.translate (-translation)))
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false) :
    ∃ finish : S.State,
      S.FiniteProduces S.seedState finish ∧
        finish.1 = hybridRaw window translation leftFinal.1
          (right.state (start + n)).1 := by
  let rightRun := omegaPlacementPrefix_isRun S right (start + n)
  have hseeded := finiteLeftOmegaRight_seededMovie_eq S window translation
    right (start + n) hseed (hstable (start + n) (by omega))
  have hglobal := bondMovieOf_eq_normalized_of_seededMovie_eq S window
    translation leftRun rightRun hseeded
  have hmatchLeft : SeedEndpointMatch S window translation leftFinal :=
    seedEndpointMatch_of_seedEvents_eq S window translation leftFinal hseed
  have hmatchRight : SeedEndpointMatch S (window.translate translation)
      (-translation) (right.state (start + n)) :=
    seedEndpointMatch_of_seedEvents_eq S (window.translate translation)
      (-translation) (right.state (start + n)) (by
        have hinverse := seedEvents_image_translate_symm S.seed S.seed_finite
          window (window.translate translation) translation hseed
        simpa using hinverse)
  have hinitial : S.seedState.1 = hybridRaw window translation
      S.seedState.1 S.seedState.1 := by
    change S.seed = hybridRaw window translation S.seed S.seed
    exact (hybridRaw_seed window translation S.seed hseedLeft hseedRight).symm
  exact finiteSplice_from_with_seedInterface S window translation leftRun
    rightRun leftRun rightRun hglobal hglobal hmatchLeft hmatchRight
    (fun {_} hsub => seedEndpointTransfer_of_targetSeed S window translation
      leftFinal _ hsub)
    (fun {_} hsub => seedEndpointTransfer_of_targetSeed S
      (window.translate translation) (-translation)
      (right.state (start + n)) _ hsub)
    (Configuration.isSubconfiguration_refl S.seed)
    (Configuration.isSubconfiguration_refl S.seed) hinitial

/-- Consecutive right omega stages after stabilization extend the current
mixed hybrid by one seeded splice block.  The left suffix is empty and the
right one-step segment has empty observable, hence empty bond, movie by the
public stable-segment lemmas; seed containment of the two current states
comes from the finite run and from `OmegaSequence.initial_le_state`. -/
theorem finiteLeftOmegaRight_seededAdvance
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal : S.State} {leftPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (right : S.OmegaSequence S.seedState) (start n : ℕ)
    (hstable : ∀ k, start ≤ k →
      omegaMoviePrefix S right (window.translate translation) k =
        translate translation (movieOf leftPlacements window))
    (hseed : seedEvents S.seed S.seed_finite window =
      (seedEvents S.seed S.seed_finite (window.translate translation)).image
        (Event.translate (-translation)))
    {current : S.State}
    (hcurrent : current.1 = hybridRaw window translation leftFinal.1
      (right.state (start + n)).1) :
    ∃ finish : S.State,
      S.FiniteProduces current finish ∧
        finish.1 = hybridRaw window translation leftFinal.1
          (right.state (start + (n + 1))).1 := by
  let later := start + n + 1
  let rightOriginal := omegaPlacementPrefix_isRun S right later
  let rightSuffix := omegaPlacementSegment_to_isRun S right
    (Nat.le_succ (start + n))
  have hseeded := finiteLeftOmegaRight_seededMovie_eq S window translation
    right later hseed (hstable later (by simp [later]; omega))
  have hglobal := bondMovieOf_eq_normalized_of_seededMovie_eq S window
    translation leftRun rightOriginal hseeded
  have hsegmentMovie : movieOf
      (omegaPlacementSegment S right (start + n) 1)
        (window.translate translation) = [] :=
    omegaPlacementSegment_movie_eq_nil_of_stable S right
      (window.translate translation)
      (translate translation (movieOf leftPlacements window)) start n hstable
  have hsegmentBond : bondMovieOf S.glue (right.state later).1
      (window.translate translation)
      (omegaPlacementSegment S right (start + n) 1) = [] :=
    bondMovieOf_eq_nil_of_movieOf_eq_nil S.glue (right.state later).1
      (window.translate translation) _ hsegmentMovie
  have hremaining : bondMovieOf S.glue leftFinal.1 window
      ([] : List S.Placement) =
      normalizedBondMovie S.glue (right.state later).1 window translation
        (omegaPlacementSegment S right (start + n) 1) := by
    unfold normalizedBondMovie
    rw [hsegmentBond]
    rfl
  have hmatchLeft : SeedEndpointMatch S window translation leftFinal :=
    seedEndpointMatch_of_seedEvents_eq S window translation leftFinal hseed
  have hmatchRight : SeedEndpointMatch S (window.translate translation)
      (-translation) (right.state later) :=
    seedEndpointMatch_of_seedEvents_eq S (window.translate translation)
      (-translation) (right.state later) (by
        have hinverse := seedEvents_image_translate_symm S.seed S.seed_finite
          window (window.translate translation) translation hseed
        simpa using hinverse)
  have hrightSuffix : S.PlacementRun (right.state (start + n))
      (omegaPlacementSegment S right (start + n) 1)
      (right.state later) := by
    simpa [later] using rightSuffix
  have htarget : right.state (start + (n + 1)) = right.state later := by
    simp [later, Nat.add_assoc]
  rcases finiteSplice_from_with_seedInterface S window translation leftRun
      rightOriginal (System.PlacementRun.nil leftFinal) hrightSuffix hglobal
      hremaining hmatchLeft hmatchRight
      (fun {_} hsub => seedEndpointTransfer_of_targetSeed S window translation
        leftFinal _ hsub)
      (fun {_} hsub => seedEndpointTransfer_of_targetSeed S
        (window.translate translation) (-translation) (right.state later) _
          hsub)
      (leftRun.isSubconfiguration S)
      (right.initial_le_state S (start + n)) hcurrent with
    ⟨finish, hproduces, hraw⟩
  exact ⟨finish, hproduces, by simpa [htarget] using hraw⟩

/-- The stabilized finite-left/omega-right targets and their seeded splice
extensions form the public generic mixed schedule. -/
noncomputable def finiteLeftOmegaRightSeededSchedule
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal : S.State} {leftPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (right : S.OmegaSequence S.seedState) (start : ℕ)
    (hstable : ∀ k, start ≤ k →
      omegaMoviePrefix S right (window.translate translation) k =
        translate translation (movieOf leftPlacements window))
    (hseed : seedEvents S.seed S.seed_finite window =
      (seedEvents S.seed S.seed_finite (window.translate translation)).image
        (Event.translate (-translation)))
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false) : MixedSchedule S where
  target n := hybridRaw window translation leftFinal.1
    (right.state (start + n)).1
  reaches n := exists_finiteLeftOmegaRight_seededTarget S window translation
    leftRun right start n hstable hseed hseedLeft hseedRight
  advance n := finiteLeftOmegaRight_seededAdvance S window translation leftRun
    right start n hstable hseed

/-- At a stabilized left stage, the complete seeded observation of the omega prefix
equals the inversely translated seeded observation of the finite right
source.  This is the orientation consumed directly by the splice scheduler at
the base window. -/
theorem omegaLeftFiniteRight_seededMovie_eq
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left : S.OmegaSequence S.seedState) (leftIndex : ℕ)
    {rightPlacements : List S.Placement}
    (hseed : seedEvents S.seed S.seed_finite window =
      (seedEvents S.seed S.seed_finite (window.translate translation)).image
        (Event.translate (-translation)))
    (hmovie : omegaMoviePrefix S left window leftIndex =
      translate (-translation)
        (movieOf rightPlacements (window.translate translation))) :
    seededMovieOf S (omegaPlacementPrefix S left leftIndex) window =
      (seededMovieOf S rightPlacements
        (window.translate translation)).translate (-translation) := by
  exact seededMovieOf_eq_translate_of_components S
    (omegaPlacementPrefix S left leftIndex) rightPlacements window
    (window.translate translation) (-translation) hseed hmovie

/-- Every post-stabilization mixed target with a finite left omega stage and
the complete finite right shore is finitely produced from the seed. -/
theorem exists_omegaLeftFiniteRight_seededTarget
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left : S.OmegaSequence S.seedState)
    {rightFinal : S.State} {rightPlacements : List S.Placement}
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (start n : ℕ)
    (hstable : ∀ k, start ≤ k → omegaMoviePrefix S left window k =
      translate (-translation)
        (movieOf rightPlacements (window.translate translation)))
    (hseed : seedEvents S.seed S.seed_finite window =
      (seedEvents S.seed S.seed_finite (window.translate translation)).image
        (Event.translate (-translation)))
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false) :
    ∃ finish : S.State,
      S.FiniteProduces S.seedState finish ∧
        finish.1 = hybridRaw window translation
          (left.state (start + n)).1 rightFinal.1 := by
  let leftRun := omegaPlacementPrefix_isRun S left (start + n)
  have hseeded := omegaLeftFiniteRight_seededMovie_eq S window translation
    left (start + n) hseed (hstable (start + n) (by omega))
  have hglobal := bondMovieOf_eq_normalized_of_seededMovie_eq S window
    translation leftRun rightRun hseeded
  have hmatchLeft : SeedEndpointMatch S window translation
      (left.state (start + n)) :=
    seedEndpointMatch_of_seedEvents_eq S window translation
      (left.state (start + n)) hseed
  have hmatchRight : SeedEndpointMatch S (window.translate translation)
      (-translation) rightFinal :=
    seedEndpointMatch_of_seedEvents_eq S (window.translate translation)
      (-translation) rightFinal (by
        have hinverse := seedEvents_image_translate_symm S.seed S.seed_finite
          window (window.translate translation) translation hseed
        simpa using hinverse)
  have hinitial : S.seedState.1 = hybridRaw window translation
      S.seedState.1 S.seedState.1 := by
    change S.seed = hybridRaw window translation S.seed S.seed
    exact (hybridRaw_seed window translation S.seed hseedLeft hseedRight).symm
  exact finiteSplice_from_with_seedInterface S window translation leftRun
    rightRun leftRun rightRun hglobal hglobal hmatchLeft hmatchRight
    (fun {_} hsub => seedEndpointTransfer_of_targetSeed S window translation
      (left.state (start + n)) _ hsub)
    (fun {_} hsub => seedEndpointTransfer_of_targetSeed S
      (window.translate translation) (-translation) rightFinal _ hsub)
    (Configuration.isSubconfiguration_refl S.seed)
    (Configuration.isSubconfiguration_refl S.seed) hinitial

/-- Consecutive left omega stages after stabilization extend the current
mixed hybrid by one seeded splice block.  The right suffix is empty and the
left one-step segment is observably, hence bond, empty; seed containment of
the two current states comes from `OmegaSequence.initial_le_state` and the
finite right run. -/
theorem omegaLeftFiniteRight_seededAdvance
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left : S.OmegaSequence S.seedState)
    {rightFinal : S.State} {rightPlacements : List S.Placement}
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (start n : ℕ)
    (hstable : ∀ k, start ≤ k → omegaMoviePrefix S left window k =
      translate (-translation)
        (movieOf rightPlacements (window.translate translation)))
    (hseed : seedEvents S.seed S.seed_finite window =
      (seedEvents S.seed S.seed_finite (window.translate translation)).image
        (Event.translate (-translation)))
    {current : S.State}
    (hcurrent : current.1 = hybridRaw window translation
      (left.state (start + n)).1 rightFinal.1) :
    ∃ finish : S.State,
      S.FiniteProduces current finish ∧
        finish.1 = hybridRaw window translation
          (left.state (start + (n + 1))).1 rightFinal.1 := by
  let later := start + n + 1
  let leftOriginal := omegaPlacementPrefix_isRun S left later
  let leftSuffix := omegaPlacementSegment_to_isRun S left
    (Nat.le_succ (start + n))
  have hseeded := omegaLeftFiniteRight_seededMovie_eq S window translation
    left later hseed (hstable later (by simp [later]; omega))
  have hglobal := bondMovieOf_eq_normalized_of_seededMovie_eq S window
    translation leftOriginal rightRun hseeded
  have hsegmentMovie : movieOf
      (omegaPlacementSegment S left (start + n) 1) window = [] :=
    omegaPlacementSegment_movie_eq_nil_of_stable S left window
      (translate (-translation)
        (movieOf rightPlacements (window.translate translation)))
      start n hstable
  have hsegmentBond : bondMovieOf S.glue (left.state later).1 window
      (omegaPlacementSegment S left (start + n) 1) = [] :=
    bondMovieOf_eq_nil_of_movieOf_eq_nil S.glue (left.state later).1 window
      _ hsegmentMovie
  have hremaining : bondMovieOf S.glue (left.state later).1 window
      (omegaPlacementSegment S left (start + n) 1) =
      normalizedBondMovie S.glue rightFinal.1 window translation
        ([] : List S.Placement) := by
    rw [hsegmentBond]
    rfl
  have hmatchLeft : SeedEndpointMatch S window translation
      (left.state later) :=
    seedEndpointMatch_of_seedEvents_eq S window translation
      (left.state later) hseed
  have hmatchRight : SeedEndpointMatch S (window.translate translation)
      (-translation) rightFinal :=
    seedEndpointMatch_of_seedEvents_eq S (window.translate translation)
      (-translation) rightFinal (by
        have hinverse := seedEvents_image_translate_symm S.seed S.seed_finite
          window (window.translate translation) translation hseed
        simpa using hinverse)
  have hleftSuffix : S.PlacementRun (left.state (start + n))
      (omegaPlacementSegment S left (start + n) 1)
      (left.state later) := by
    simpa [later] using leftSuffix
  have htarget : left.state (start + (n + 1)) = left.state later := by
    simp [later, Nat.add_assoc]
  rcases finiteSplice_from_with_seedInterface S window translation
      leftOriginal rightRun hleftSuffix (System.PlacementRun.nil rightFinal)
      hglobal hremaining hmatchLeft hmatchRight
      (fun {_} hsub => seedEndpointTransfer_of_targetSeed S window translation
        (left.state later) _ hsub)
      (fun {_} hsub => seedEndpointTransfer_of_targetSeed S
        (window.translate translation) (-translation) rightFinal _ hsub)
      (left.initial_le_state S (start + n))
      (rightRun.isSubconfiguration S) hcurrent with
    ⟨finish, hproduces, hraw⟩
  exact ⟨finish, hproduces, by simpa [htarget] using hraw⟩

/-- The stabilized omega-left/finite-right targets and their seeded splice
extensions form the public generic mixed schedule. -/
noncomputable def omegaLeftFiniteRightSeededSchedule
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left : S.OmegaSequence S.seedState)
    {rightFinal : S.State} {rightPlacements : List S.Placement}
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (start : ℕ)
    (hstable : ∀ k, start ≤ k → omegaMoviePrefix S left window k =
      translate (-translation)
        (movieOf rightPlacements (window.translate translation)))
    (hseed : seedEvents S.seed S.seed_finite window =
      (seedEvents S.seed S.seed_finite (window.translate translation)).image
        (Event.translate (-translation)))
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false) : MixedSchedule S where
  target n := hybridRaw window translation (left.state (start + n)).1
    rightFinal.1
  reaches n := exists_omegaLeftFiniteRight_seededTarget S window translation
    left rightRun start n hstable hseed hseedLeft hseedRight
  advance n := omegaLeftFiniteRight_seededAdvance S window translation left
    rightRun start n hstable hseed

end

end Movies

end Tile


