-- Prove2me | Definitions.hex_e1.hex_03.Def_Tile_Movies_SeedTrace
-- name    : Tile_Movies_SeedTrace
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:19:54.161295+00:00
-- url     : https://prove2.me/theorems/e103f683-470b-41ad-94da-5ecdb1159b1f
-- title:
--   Tile.Movies.SeedTrace
-- statement:
--   Seed-aware window movies.
--
--   Definition layer of module `Tile.Movies.SeedTrace` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Movies/SeedTrace.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_08.hex_21.Def_Tile_Movies_Trace

namespace Tile

namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*}

/-- Translation of events is injective because inverse translation recovers
the original physical source while direction and label are unchanged. -/
theorem Event.translate_injective (v : Geometry.Position d) :
    Function.Injective (Event.translate v : Event d Label → Event d Label) := by
  intro first second heq
  have hinverse := congrArg (Event.translate (-v)) heq
  simpa using hinverse

/-- All nonblank seed glues lying on a window boundary, as an unordered
finite set.

The finite-support proof is used only to form a `Finset` of occupied cells.
No conversion to an ordered list occurs, so the definition invents no chronology among
distinct seed tiles.  Within a single tile, `eventsOf` merely enumerates its
finitely many oriented faces before duplicate removal by `toFinset`. -/
noncomputable def seedEvents
    (seed : RawAssembly d (GluePort Label))
    (hfinite : seed.support.Finite) (window : Geometry.Window d) :
    Finset (Event d Label) := by
  classical
  exact hfinite.toFinset.biUnion fun position =>
    match seed position with
    | none => ∅
    | some tile => (eventsOf window position tile).toFinset

/-- Exact provenance of an unordered seed event: it is owned by the seed tile
at its source, carries that tile's actual glue in its stated direction, and
its oriented face lies on the derived window boundary. -/
theorem mem_seedEvents_iff
    (seed : RawAssembly d (GluePort Label))
    (hfinite : seed.support.Finite) (window : Geometry.Window d)
    (event : Event d Label) :
    event ∈ seedEvents seed hfinite window ↔
      ∃ tile, seed event.source = some tile ∧
        tile event.direction = some event.label ∧
          event.face ∈ window.boundary := by
  classical
  constructor
  · intro hmem
    rw [seedEvents, Finset.mem_biUnion] at hmem
    rcases hmem with ⟨position, _hposition, hevent⟩
    cases hseed : seed position with
    | none => simp [hseed] at hevent
    | some tile =>
        have hevents : event ∈ eventsOf window position tile := by
          simpa [hseed] using hevent
        have hdata := (mem_eventsOf_iff window position tile event).mp hevents
        refine ⟨tile, ?_, hdata.1, hdata.2.2⟩
        rw [hdata.2.1]
        exact hseed
  · rintro ⟨tile, hseed, hport, hboundary⟩
    rw [seedEvents, Finset.mem_biUnion]
    refine ⟨event.source, ?_, ?_⟩
    · have hsupport : event.source ∈ seed.support := by
        change seed event.source ≠ none
        simp [hseed]
      simpa using hsupport
    · rw [hseed]
      simp only [List.mem_toFinset]
      exact (mem_eventsOf_iff window event.source tile event).mpr
        ⟨hport, rfl, hboundary⟩

/-- Soundness projection for time-zero events.  Membership cannot arise from
the finiteness witness alone; it exposes a concrete owning seed tile and
boundary glue. -/
theorem seedEvent_sound
    (seed : RawAssembly d (GluePort Label))
    (hfinite : seed.support.Finite) (window : Geometry.Window d)
    {event : Event d Label} (hmem : event ∈ seedEvents seed hfinite window) :
    ∃ tile, seed event.source = some tile ∧
      tile event.direction = some event.label ∧
        event.face ∈ window.boundary :=
  (mem_seedEvents_iff seed hfinite window event).mp hmem

/-- Completeness projection for time-zero events.  Every actual nonblank seed
port on the derived boundary occurs in the unordered seed-event set. -/
theorem seedEvent_complete
    (seed : RawAssembly d (GluePort Label))
    (hfinite : seed.support.Finite) (window : Geometry.Window d)
    (event : Event d Label) (tile : TileType d (GluePort Label))
    (hseed : seed event.source = some tile)
    (hport : tile event.direction = some event.label)
    (hboundary : event.face ∈ window.boundary) :
    event ∈ seedEvents seed hfinite window :=
  (mem_seedEvents_iff seed hfinite window event).mpr
    ⟨tile, hseed, hport, hboundary⟩

/-- A normalized seed-event equality read in the opposite coordinate frame.
This is the set-level symmetry used by mirror splices; it translates the
observation, never the anchored seed assembly or a completed production. -/
theorem seedEvents_image_translate_symm
    (seed : RawAssembly d (GluePort Label)) (hfinite : seed.support.Finite)
    (firstWindow secondWindow : Geometry.Window d)
    (translation : Geometry.Position d)
    (h : seedEvents seed hfinite firstWindow =
      (seedEvents seed hfinite secondWindow).image
        (Event.translate (-translation))) :
    seedEvents seed hfinite secondWindow =
      (seedEvents seed hfinite firstWindow).image
        (Event.translate translation) := by
  rw [h, Finset.image_image]
  ext event
  simp [Function.comp_def]

/-- A window movie with an unordered time-zero seed interface and a
chronological list of later placement batches.  The two fields intentionally
use different containers because only the latter has a physical time order.
-/
@[ext]
structure SeededMovie (d : ℕ) (Label : Type*) where
  seed : Finset (Event d Label)
  placements : List (Batch d Label)

namespace SeededMovie

/-- Translate both components of a seeded movie without imposing an order on
the seed events. -/
noncomputable def translate (v : Geometry.Position d)
    (movie : SeededMovie d Label) : SeededMovie d Label := by
  classical
  exact
    { seed := movie.seed.image (Event.translate v)
      placements := Movies.translate v movie.placements }

/-- The seed component of a translated movie is the unordered image of its
time-zero events. -/
@[simp]
theorem translate_seed (v : Geometry.Position d)
    (movie : SeededMovie d Label) :
    (movie.translate v).seed = movie.seed.image (Event.translate v) := rfl

/-- The placement component retains its chronological order under the
existing batchwise movie translation. -/
@[simp]
theorem translate_placements (v : Geometry.Position d)
    (movie : SeededMovie d Label) :
    (movie.translate v).placements = Movies.translate v movie.placements := rfl

/-- An event occurs in a seeded movie if it is exposed at time zero by the
seed or belongs to one of the later chronological placement batches. -/
def HasEvent (movie : SeededMovie d Label) (event : Event d Label) : Prop :=
  event ∈ movie.seed ∨
    ∃ batch ∈ movie.placements, event ∈ batch.events

/-- Event occurrence is invariant under translating the entire seeded movie
and the queried physical event together. -/
theorem hasEvent_translate_iff (v : Geometry.Position d)
    (movie : SeededMovie d Label) (event : Event d Label) :
    (movie.translate v).HasEvent (event.translate v) ↔
      movie.HasEvent event := by
  classical
  constructor
  · rintro (hseed | ⟨batch, hbatch, hevent⟩)
    · rcases Finset.mem_image.mp hseed with ⟨original, horiginal, heq⟩
      exact Or.inl ((Event.translate_injective v heq).symm ▸ horiginal)
    · rw [translate_placements] at hbatch
      unfold Movies.translate at hbatch
      rcases List.mem_map.mp hbatch with ⟨original, horiginal, rfl⟩
      rw [Batch.translate_events] at hevent
      rcases List.mem_map.mp hevent with ⟨sourceEvent, hsourceEvent, heq⟩
      have hsourceEq : sourceEvent = event :=
        Event.translate_injective v heq
      subst sourceEvent
      exact Or.inr ⟨original, horiginal, hsourceEvent⟩
  · rintro (hseed | ⟨batch, hbatch, hevent⟩)
    · exact Or.inl (Finset.mem_image.mpr ⟨event, hseed, rfl⟩)
    · refine Or.inr ⟨batch.translate v, ?_, ?_⟩
      · rw [translate_placements]
        unfold Movies.translate
        exact List.mem_map.mpr ⟨batch, hbatch, rfl⟩
      · rw [Batch.translate_events]
        exact List.mem_map.mpr ⟨event, hevent, rfl⟩

end SeededMovie

variable [DecidableEq Label]

/-- Seed-aware movie generated from a standard aTAM system and a later
placement history.  System seed finiteness supplies the unordered initial
interface; `movieOf` supplies the ordered placement component. -/
noncomputable def seededMovieOf (S : System d Label)
    (placements : List S.Placement) (window : Geometry.Window d) :
    SeededMovie d Label where
  seed := seedEvents S.seed S.seed_finite window
  placements := movieOf placements window

/-- Seed-field provenance in a generated seeded movie is exactly ownership by
an actual seed tile together with its nonblank boundary port. -/
theorem mem_seededMovieOf_seed_iff (S : System d Label)
    (placements : List S.Placement) (window : Geometry.Window d)
    (event : Event d Label) :
    event ∈ (seededMovieOf S placements window).seed ↔
      ∃ tile, S.seed event.source = some tile ∧
        tile event.direction = some event.label ∧
          event.face ∈ window.boundary := by
  exact mem_seedEvents_iff S.seed S.seed_finite window event

/-- Placement-field provenance in a generated seeded movie is exactly
generation by one advertised later placement.  This statement keeps the
placement chronology outside the event itself while retaining an explicit
source witness. -/
theorem mem_seededMovieOf_placements_iff (S : System d Label)
    (placements : List S.Placement) (window : Geometry.Window d)
    (event : Event d Label) :
    (∃ batch ∈ (seededMovieOf S placements window).placements,
        event ∈ batch.events) ↔
      ∃ placement ∈ placements,
        event ∈ eventsOf window placement.position placement.tile := by
  constructor
  · rintro ⟨batch, hbatch, hevent⟩
    rcases (mem_movieOf_iff placements window batch).mp hbatch with
      ⟨placement, hplacement, hgenerated⟩
    exact ⟨placement, hplacement,
      event_of_nonemptyBatchOf_eq_some window placement.position
        placement.tile hgenerated hevent⟩
  · rintro ⟨placement, hplacement, hevent⟩
    exact exists_movieBatch_of_event placements window hplacement hevent

/-- Complete seed-or-placement provenance for every event in a generated
seeded movie.  At this raw-list interface the disjunction is not asserted to
be exclusive, because `seededMovieOf` accepts an arbitrary placement list.
When that list is certified by a run from `S.seedState`, placement vacancy and
seed persistence separate the two ownership routes; this theorem needs only
their exhaustive union. -/
theorem seededMovieOf_hasEvent_iff (S : System d Label)
    (placements : List S.Placement) (window : Geometry.Window d)
    (event : Event d Label) :
    (seededMovieOf S placements window).HasEvent event ↔
      (∃ tile, S.seed event.source = some tile ∧
        tile event.direction = some event.label ∧
          event.face ∈ window.boundary) ∨
      (∃ placement ∈ placements,
        event ∈ eventsOf window placement.position placement.tile) := by
  unfold SeededMovie.HasEvent
  rw [mem_seededMovieOf_seed_iff,
    mem_seededMovieOf_placements_iff]

end

end Movies

end Tile


