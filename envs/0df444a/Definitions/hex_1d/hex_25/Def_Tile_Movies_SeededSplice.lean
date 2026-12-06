-- Prove2me | Definitions.hex_1d.hex_25.Def_Tile_Movies_SeededSplice
-- name    : Tile_Movies_SeededSplice
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:29:37.652483+00:00
-- url     : https://prove2.me/theorems/1d25a3e5-819a-4e78-80ac-920674cab797
-- title:
--   Tile.Movies.SeededSplice
-- statement:
--   Seed-aware Window Movie splicing.
--
--   Definition layer of module `Tile.Movies.SeededSplice` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Movies/SeededSplice.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_e1.hex_03.Def_Tile_Movies_SeedTrace
import Definitions.hex_15.hex_2d.Def_Tile_Movies_Splice

namespace Tile

namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace SeededMovie

/-- A positive mate of an oriented event occurs either in the simultaneous
seed interface or in one later placement batch. -/
def HasMateEvent (glue : GluePhysics Label) (movie : SeededMovie d Label)
    (event : Event d Label) : Prop :=
  0 < glue.strength event.label ∧
    ∃ mateEvent, movie.HasEvent mateEvent ∧
      mateEvent.source = event.face.neighbor ∧
        mateEvent.direction = event.direction.opposite ∧
          mateEvent.label = event.label

omit [DecidableEq Label] in
/-- The seed-aware mate predicate is covariant under simultaneous translation
of the complete observation and the queried event. -/
@[simp]
theorem hasMateEvent_translate_iff (glue : GluePhysics Label)
    (v : Geometry.Position d) (movie : SeededMovie d Label)
    (event : Event d Label) :
    (movie.translate v).HasMateEvent glue (event.translate v) ↔
      movie.HasMateEvent glue event := by
  constructor
  · rintro ⟨hstrength, translatedMate, hmate, hsource, hdirection, hlabel⟩
    let mateEvent := translatedMate.translate (-v)
    have hmateOriginal : movie.HasEvent mateEvent := by
      apply (hasEvent_translate_iff v movie mateEvent).mp
      simpa [mateEvent] using hmate
    refine ⟨hstrength, mateEvent, hmateOriginal, ?_, ?_, ?_⟩
    · have hsource' : Geometry.Position.translate v mateEvent.source =
          Geometry.Position.translate v event.face.neighbor := by
        calc
          Geometry.Position.translate v mateEvent.source =
              translatedMate.source := by simp [mateEvent]
          _ = (event.translate v).face.neighbor := hsource
          _ = Geometry.Position.translate v event.face.neighbor := by
            rw [Event.face_translate, Geometry.Face.translate_neighbor]
      have := congrArg (Geometry.Position.translate (-v)) hsource'
      simpa using this
    · simpa [mateEvent] using hdirection
    · simpa [mateEvent] using hlabel
  · rintro ⟨hstrength, mateEvent, hmate, hsource, hdirection, hlabel⟩
    refine ⟨hstrength, mateEvent.translate v, ?_, ?_, ?_, ?_⟩
    · exact (hasEvent_translate_iff v movie mateEvent).mpr hmate
    · calc
        (mateEvent.translate v).source =
            Geometry.Position.translate v mateEvent.source := rfl
        _ = Geometry.Position.translate v event.face.neighbor :=
          congrArg (Geometry.Position.translate v) hsource
        _ = (event.translate v).face.neighbor := by
          rw [Event.face_translate, Geometry.Face.translate_neighbor]
    · simpa using hdirection
    · simpa using hlabel

end SeededMovie

/-- On a generated seed-aware movie, eventual positive bonding is equivalent
to the existence of the oppositely oriented mate in either the seed snapshot
or a later placement batch. -/
theorem eventuallyBonded_iff_seededMovie_hasMateEvent
    (S : System d Label) {final : S.State}
    {placements : List S.Placement}
    (run : S.PlacementRun S.seedState placements final)
    (window : Geometry.Window d)
    {batch : Batch d Label}
    (hbatch : batch ∈ movieOf placements window)
    {event : Event d Label} (hevent : event ∈ batch.events) :
    EventuallyBonded S.glue final.1 event ↔
      (seededMovieOf S placements window).HasMateEvent S.glue event := by
  rcases (mem_movieOf_iff placements window batch).mp hbatch with
    ⟨sourcePlacement, hsourcePlacementMem, hsourceBatch⟩
  have heventGenerated := event_of_nonemptyBatchOf_eq_some window
    sourcePlacement.position sourcePlacement.tile hsourceBatch hevent
  have heventData := (mem_eventsOf_iff window sourcePlacement.position
    sourcePlacement.tile event).mp heventGenerated
  have hsourceFinal : final.1 sourcePlacement.position =
      some sourcePlacement.tile :=
    run.final_value_of_mem S hsourcePlacementMem
  have hsourceAtEvent : final.1 event.source =
      some sourcePlacement.tile := by
    rw [heventData.2.1]
    exact hsourceFinal
  constructor
  · intro hbonded
    have hbondedData :=
      (eventuallyBonded_iff S.glue final.1 event).mp hbonded
    rcases exists_label_of_positiveBond S.glue final.1 event.face
        hbondedData.1 with
      ⟨sourceTile, neighborTile, label, hsource, hneighbor,
        hsourcePort, hneighborPort, hstrength⟩
    have hsourceTile : sourceTile = sourcePlacement.tile :=
      Configuration.value_unique hsource hsourceAtEvent
    subst sourceTile
    have heventLabel : label = event.label := by
      exact Option.some.inj
        (hsourcePort.symm.trans heventData.1)
    subst label
    have hmateBoundary : event.face.mate ∈ window.boundary :=
      (Geometry.Window.mate_mem_boundary_iff window event.face).mpr
        heventData.2.2
    let mateEvent : Event d Label :=
      ⟨event.face.neighbor, event.direction.opposite, event.label⟩
    have hmateGenerated : mateEvent ∈
        eventsOf window event.face.neighbor neighborTile := by
      apply (mem_eventsOf_iff window event.face.neighbor neighborTile
        mateEvent).mpr
      exact ⟨hneighborPort, rfl, by
        simpa [mateEvent, Event.face] using hmateBoundary⟩
    have hmateOccurrence :
        (seededMovieOf S placements window).HasEvent mateEvent := by
      rcases run.start_value_or_exists_placement S hneighbor with
        hseedValue | ⟨neighborPlacement, hneighborPlacementMem,
          hneighborPosition, hneighborTile⟩
      · left
        change S.seed event.face.neighbor = some neighborTile at hseedValue
        apply seedEvent_complete S.seed S.seed_finite window mateEvent
          neighborTile
        · simpa [mateEvent] using hseedValue
        · exact hneighborPort
        · simpa [mateEvent, Event.face] using hmateBoundary
      · right
        have hneighborPlacementEq : neighborPlacement =
            ({ position := event.face.neighbor,
               tile := neighborTile } : S.Placement) := by
          apply System.Placement.ext
          · exact hneighborPosition
          · exact hneighborTile
        subst neighborPlacement
        exact exists_movieBatch_of_event placements window
          hneighborPlacementMem hmateGenerated
    exact ⟨hstrength, mateEvent, hmateOccurrence, rfl, rfl, rfl⟩
  · rintro ⟨hstrength, mateEvent, hmateOccurrence,
      hmateSource, hmateDirection, hmateLabel⟩
    have hneighborAtFace : ∃ mateTile,
        final.1 event.face.neighbor = some mateTile ∧
          mateTile event.direction.opposite = some event.label := by
      rcases (seededMovieOf_hasEvent_iff S placements window mateEvent).mp
          hmateOccurrence with
        ⟨mateTile, hseedValue, hmatePort, _hmateBoundary⟩ |
          ⟨matePlacement, hmatePlacementMem, hmateGenerated⟩
      · have hseedFinal := run.isSubconfiguration S mateEvent.source
          mateTile hseedValue
        refine ⟨mateTile, ?_, ?_⟩
        · simpa [hmateSource] using hseedFinal
        · calc
            mateTile event.direction.opposite =
                mateTile mateEvent.direction := by rw [hmateDirection]
            _ = some mateEvent.label := hmatePort
            _ = some event.label := congrArg some hmateLabel
      · have hmateData := (mem_eventsOf_iff window matePlacement.position
          matePlacement.tile mateEvent).mp hmateGenerated
        have hmateFinal := run.final_value_of_mem S hmatePlacementMem
        refine ⟨matePlacement.tile, ?_, ?_⟩
        · calc
            final.1 event.face.neighbor = final.1 mateEvent.source :=
              congrArg final.1 hmateSource.symm
            _ = final.1 matePlacement.position :=
              congrArg final.1 hmateData.2.1
            _ = some matePlacement.tile := hmateFinal
        · calc
            matePlacement.tile event.direction.opposite =
                matePlacement.tile mateEvent.direction := by
              rw [hmateDirection]
            _ = some mateEvent.label := hmateData.1
            _ = some event.label := congrArg some hmateLabel
    rcases hneighborAtFace with ⟨mateTile, hneighborFinal, hmatePort⟩
    apply (eventuallyBonded_iff S.glue final.1 event).mpr
    constructor
    · unfold PositiveBond faceStrength bondStrength
      simp only [Event.face, Geometry.Face.based_cell,
        Geometry.Face.based_direction] at hneighborFinal ⊢
      rw [hsourceAtEvent, hneighborFinal]
      simp only
      rw [heventData.1, hmatePort]
      simpa [GluePhysics.interactionLaw] using hstrength
    · rw [hsourceAtEvent]
      exact heventData.1

/-- Equality of complete seed-aware movies transports eventual-bond status
for every later placement event, and therefore transports the chronological
bond-forming placement trace. -/
theorem bondTrace_seededMovieOf_eq_translate
    (S : System d Label)
    {leftFinal rightFinal : S.State}
    {leftPlacements rightPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (leftWindow rightWindow : Geometry.Window d)
    (v : Geometry.Position d)
    (hmovie : seededMovieOf S leftPlacements leftWindow =
      (seededMovieOf S rightPlacements rightWindow).translate v) :
    bondTrace S.glue leftFinal.1 (movieOf leftPlacements leftWindow) =
      Movies.translate v
        (bondTrace S.glue rightFinal.1
          (movieOf rightPlacements rightWindow)) := by
  have hplacements : movieOf leftPlacements leftWindow =
      Movies.translate v (movieOf rightPlacements rightWindow) :=
    congrArg SeededMovie.placements hmovie
  rw [hplacements]
  apply bondTrace_eq_translate_of_eventuallyBonded_iff
  intro batch hbatch event hevent
  have hrightBatch : batch ∈ movieOf rightPlacements rightWindow := hbatch
  have hleftBatch : batch.translate v ∈ movieOf leftPlacements leftWindow := by
    rw [hplacements]
    unfold Movies.translate
    exact List.mem_map.mpr ⟨batch, hbatch, rfl⟩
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

/-- Complete seeded-movie equality implies the normalized bond-movie equality
consumed by the finite scheduler; this is a derived fact, not an independent
splice premise. -/
theorem bondMovieOf_eq_normalized_of_seededMovie_eq
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal rightFinal : S.State}
    {leftPlacements rightPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (hmovie : seededMovieOf S leftPlacements window =
      (seededMovieOf S rightPlacements
        (window.translate translation)).translate (-translation)) :
    bondMovieOf S.glue leftFinal.1 window leftPlacements =
      normalizedBondMovie S.glue rightFinal.1 window translation
        rightPlacements := by
  rw [bondMovieOf_eq_bondTrace_movieOf S.glue leftFinal.1 window]
  unfold normalizedBondMovie
  rw [bondMovieOf_eq_bondTrace_movieOf S.glue rightFinal.1
    (window.translate translation)]
  exact bondTrace_seededMovieOf_eq_translate S leftRun rightRun window
    (window.translate translation) (-translation) hmovie

/-- Equality of the two unordered time-zero interfaces identifies every
positive source-seed endpoint with an equally oriented target-seed endpoint
in the translated window.  Placement histories are intentionally absent:
`seedEvents_eq_iff` shows that this premise depends only on the anchored seed,
the two windows, and their translation.  Persistence into a later target
state is deliberately left to `SeedEndpointTransfer`. -/
theorem seedEndpointMatch_of_seedEvents_eq
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d) (sourceFinal : S.State)
    (hseedEvents : seedEvents S.seed S.seed_finite window =
      (seedEvents S.seed S.seed_finite
        (window.translate translation)).image
          (Event.translate (-translation))) :
    SeedEndpointMatch S window translation sourceFinal := by
  intro q sourceTile direction hsourceFinal hboundary hpositive hsourceSeed
  rcases exists_label_of_positiveBond S.glue sourceFinal.1
      (Geometry.Face.based q direction) hpositive with
    ⟨observedSource, _neighborTile, label, hobservedSource, _hneighbor,
      hsourcePort, _hneighborPort, _hstrength⟩
  have hobservedAtQ : sourceFinal.1 q = some observedSource := by
    simpa using hobservedSource
  have hsourceTile : observedSource = sourceTile :=
    Configuration.value_unique hobservedAtQ hsourceFinal
  subst observedSource
  let sourceEvent : Event d Label := ⟨q, direction, label⟩
  have hsourceEvent : sourceEvent ∈
      seedEvents S.seed S.seed_finite window := by
    apply seedEvent_complete S.seed S.seed_finite window sourceEvent
      sourceTile hsourceSeed hsourcePort
    simpa [sourceEvent, Event.face] using hboundary
  have hnormalizedTarget : sourceEvent ∈
      (seedEvents S.seed S.seed_finite
        (window.translate translation)).image
          (Event.translate (-translation)) := by
    rw [← hseedEvents]
    exact hsourceEvent
  rcases Finset.mem_image.mp hnormalizedTarget with
    ⟨targetEvent, htargetEvent, htranslateEvent⟩
  have htargetSource : targetEvent.source =
      Geometry.Position.translate translation q := by
    have hsource := congrArg Event.source htranslateEvent
    have hdenormalized :=
      congrArg (Geometry.Position.translate translation) hsource
    simpa [sourceEvent] using hdenormalized
  have htargetDirection : targetEvent.direction = direction := by
    have := congrArg Event.direction htranslateEvent
    simpa [sourceEvent] using this
  have htargetLabel : targetEvent.label = label := by
    have := congrArg Event.label htranslateEvent
    simpa [sourceEvent] using this
  rcases seedEvent_sound S.seed S.seed_finite
      (window.translate translation) htargetEvent with
    ⟨targetTile, htargetSeed, htargetPort, _htargetBoundary⟩
  refine ⟨targetTile, ?_, ?_⟩
  · simpa [htargetSource] using htargetSeed
  · calc
      targetTile direction = targetTile targetEvent.direction := by
        rw [htargetDirection]
      _ = some targetEvent.label := htargetPort
      _ = some label := congrArg some htargetLabel
      _ = sourceTile direction := hsourcePort.symm

end

end Movies

end Tile


