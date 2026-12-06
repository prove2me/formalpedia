-- Prove2me | Definitions.hex_15.hex_2d.Def_Tile_Movies_Splice
-- name    : Tile_Movies_Splice
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:23:41.159328+00:00
-- url     : https://prove2.me/theorems/152d176b-9b26-47e0-b6cd-7aff5e143d0d
-- title:
--   Tile.Movies.Splice
-- statement:
--   Finite bond-window splicing.
--
--   Definition layer of module `Tile.Movies.Splice` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Movies/Splice.lean

import Definitions.hex_f2.hex_d8.Def_Tile_Movies_BondTrace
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

namespace Tile

namespace Movies

open ATAM

variable {d : ℕ} {Label : Type*}

/-- Normalize a position from the translated second window back to the first
window's coordinate frame. -/
def normalizePosition (translation p : Geometry.Position d) :
    Geometry.Position d :=
  Geometry.Position.translate (-translation) p

@[simp]
theorem denormalize_normalizePosition (translation p : Geometry.Position d) :
    Geometry.Position.translate translation
      (normalizePosition translation p) = p := by
  simp [normalizePosition]

/-- Pointwise hybrid: retain the false shore of `left` and the true shore of
`right`, after translating the latter back into the first window's frame. -/
def hybridRaw (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left right : RawAssembly d (GluePort Label)) :
    RawAssembly d (GluePort Label) :=
  fun p => if window p then right.translate (-translation) p else left p

@[simp]
theorem hybridRaw_of_false (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left right : RawAssembly d (GluePort Label))
    {p : Geometry.Position d} (hside : window p = false) :
    hybridRaw window translation left right p = left p := by
  simp [hybridRaw, hside]

@[simp]
theorem hybridRaw_of_true (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left right : RawAssembly d (GluePort Label))
    {p : Geometry.Position d} (hside : window p = true) :
    hybridRaw window translation left right p =
      right.translate (-translation) p := by
  simp [hybridRaw, hside]

/-- Two-source freshness criterion at an untranslated hybrid coordinate.  If
the left source is vacant there and the right source is vacant at the
denormalized coordinate, the hybrid is vacant independently of which shore
the coordinate occupies. -/
theorem hybridRaw_vacant_original
    (window : Geometry.Window d) (translation : Geometry.Position d)
    (left right : RawAssembly d (GluePort Label))
    (p : Geometry.Position d)
    (hleft : Configuration.Vacant left p)
    (hright : Configuration.Vacant right
      (Geometry.Position.translate translation p)) :
    Configuration.Vacant (hybridRaw window translation left right) p := by
  change hybridRaw window translation left right p = none
  change left p = none at hleft
  change right (Geometry.Position.translate translation p) = none at hright
  cases hside : window p with
  | false => simpa [hybridRaw, hside] using hleft
  | true =>
      rw [hybridRaw_of_true _ _ _ _ hside]
      have htranslate := Configuration.translate_apply (-translation) right
        (Geometry.Position.translate translation p)
      simpa using htranslate.trans hright

/-- Symmetric two-source freshness criterion at the normalized copy of a
right-source coordinate. -/
theorem hybridRaw_vacant_normalized
    (window : Geometry.Window d) (translation : Geometry.Position d)
    (left right : RawAssembly d (GluePort Label))
    (p : Geometry.Position d)
    (hleft : Configuration.Vacant left (normalizePosition translation p))
    (hright : Configuration.Vacant right p) :
    Configuration.Vacant (hybridRaw window translation left right)
      (normalizePosition translation p) := by
  change hybridRaw window translation left right
    (normalizePosition translation p) = none
  change left (normalizePosition translation p) = none at hleft
  change right p = none at hright
  cases hside : window (normalizePosition translation p) with
  | false => simpa [hybridRaw, hside] using hleft
  | true =>
      rw [hybridRaw_of_true _ _ _ _ hside]
      have htranslate := Configuration.translate_apply (-translation) right p
      simpa [normalizePosition] using htranslate.trans hright

/-- Updating a retained left-shore cell updates exactly that hybrid cell. -/
theorem hybridRaw_place_left (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left right : RawAssembly d (GluePort Label))
    (p : Geometry.Position d) (tile : TileType d (GluePort Label))
    (hside : window p = false) :
    hybridRaw window translation (left.place p tile) right =
      (hybridRaw window translation left right).place p tile := by
  funext q
  by_cases hqp : q = p
  · subst q
    simp [hybridRaw, hside]
  · cases hqside : window q <;>
      simp [hybridRaw, hqside, Configuration.place, hqp]

/-- Updating a discarded left-shore cell leaves the hybrid unchanged. -/
theorem hybridRaw_place_left_ignored (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left right : RawAssembly d (GluePort Label))
    (p : Geometry.Position d) (tile : TileType d (GluePort Label))
    (hside : window p = true) :
    hybridRaw window translation (left.place p tile) right =
      hybridRaw window translation left right := by
  funext q
  by_cases hqp : q = p
  · subst q
    simp [hybridRaw, hside]
  · cases hqside : window q <;>
      simp [hybridRaw, hqside, Configuration.place, hqp]

/-- Updating a retained second-run cell updates exactly its normalized hybrid
cell. -/
theorem hybridRaw_place_right (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left right : RawAssembly d (GluePort Label))
    (p : Geometry.Position d) (tile : TileType d (GluePort Label))
    (hside : (window.translate translation) p = true) :
    hybridRaw window translation left (right.place p tile) =
      (hybridRaw window translation left right).place
        (normalizePosition translation p) tile := by
  have hnormalized : window (normalizePosition translation p) = true := by
    simpa [Geometry.Window.translate, normalizePosition,
      Geometry.Position.translate, sub_eq_add_neg, add_comm] using hside
  change window (Geometry.Position.translate (-translation) p) = true at hnormalized
  funext q
  unfold hybridRaw normalizePosition
  rw [Configuration.translate_place]
  by_cases hqp : q = Geometry.Position.translate (-translation) p
  · subst q
    simp [hnormalized]
  · cases hqside : window q <;>
      simp [hqside, Configuration.place, hqp]

/-- Updating a discarded second-run cell leaves the hybrid unchanged. -/
theorem hybridRaw_place_right_ignored (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left right : RawAssembly d (GluePort Label))
    (p : Geometry.Position d) (tile : TileType d (GluePort Label))
    (hside : (window.translate translation) p = false) :
    hybridRaw window translation left (right.place p tile) =
      hybridRaw window translation left right := by
  have hnormalized : window (normalizePosition translation p) = false := by
    simpa [Geometry.Window.translate, normalizePosition,
      Geometry.Position.translate, sub_eq_add_neg, add_comm] using hside
  change window (Geometry.Position.translate (-translation) p) = false at hnormalized
  funext q
  unfold hybridRaw
  rw [Configuration.translate_place]
  by_cases hqp : q = Geometry.Position.translate (-translation) p
  · subst q
    simp [hnormalized]
  · cases hqside : window q <;>
      simp [Configuration.place, hqp]

/-- The hybrid exposes the left source exactly at every false-shore neighbor.
-/
theorem contribution_hybridRaw_left_of_sameSide
    [DecidableEq Label] (glue : GluePhysics Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left right : RawAssembly d (GluePort Label))
    (p : Geometry.Position d) (tile : TileType d (GluePort Label))
    (direction : Geometry.Direction d)
    (hneighborside : window
      (Geometry.Position.translate direction.step p) = false) :
    contribution glue.interactionLaw
        (hybridRaw window translation left right) p tile direction =
      contribution glue.interactionLaw left p tile direction := by
  unfold contribution
  rw [hybridRaw_of_false _ _ _ _ hneighborside]

/-- Whole-seed hypotheses for the two natural left shores make the initial
hybrid exactly the anchored seed, including multi-tile seeds. -/
theorem hybridRaw_seed
    (window : Geometry.Window d) (translation : Geometry.Position d)
    (seed : RawAssembly d (GluePort Label))
    (hleft : seed.support ⊆ window.shore false)
    (hright : seed.support ⊆ (window.translate translation).shore false) :
    hybridRaw window translation seed seed = seed := by
  funext p
  cases hside : window p with
  | false => simp [hybridRaw, hside]
  | true =>
      have hpNone : seed p = none := by
        cases hp : seed p with
        | none => rfl
        | some tile =>
            have hpSupport : p ∈ seed.support := by
              simp [Configuration.support, hp]
            have := hleft hpSupport
            simp [Geometry.Window.shore, hside] at this
      have htranslatedNone :
          seed.translate (-translation) p = none := by
        cases hq : seed.translate (-translation) p with
        | none => rfl
        | some tile =>
            have hqRaw : seed (Geometry.Position.translate translation p) =
                some tile := by
              simpa [Configuration.translate,
                Geometry.Position.translate, add_comm] using hq
            have hqSupport : Geometry.Position.translate translation p ∈
                seed.support := by
              simp [Configuration.support, hqRaw]
            have hqSide := hright hqSupport
            have htranslatedSide :
                (window.translate translation)
                    (Geometry.Position.translate translation p) = true := by
              simpa using hside
            simp [Geometry.Window.shore, htranslatedSide] at hqSide
      simp [hybridRaw, hside, hpNone, htranslatedNone]

section Scheduler

variable [DecidableEq Label]

/-- The second movie normalized into the first window's coordinate frame. -/
noncomputable def normalizedBondMovie (glue : GluePhysics Label)
    (final : RawAssembly d (GluePort Label))
    (window : Geometry.Window d) (translation : Geometry.Position d)
    {S : System d Label} (placements : List S.Placement) :
    List (Batch d Label) :=
  Movies.translate (-translation)
    (bondMovieOf glue final (window.translate translation) placements)

@[simp]
theorem bondMovieOf_cons_of_none (glue : GluePhysics Label)
    (final : RawAssembly d (GluePort Label)) (window : Geometry.Window d)
    {S : System d Label} (placement : S.Placement)
    (rest : List S.Placement)
    (hbatch : bondBatchOf glue final window placement = none) :
    bondMovieOf glue final window (placement :: rest) =
      bondMovieOf glue final window rest := by
  simp [bondMovieOf, hbatch]

@[simp]
theorem bondMovieOf_cons_of_some (glue : GluePhysics Label)
    (final : RawAssembly d (GluePort Label)) (window : Geometry.Window d)
    {S : System d Label} (placement : S.Placement)
    (rest : List S.Placement) (batch : Batch d Label)
    (hbatch : bondBatchOf glue final window placement = some batch) :
    bondMovieOf glue final window (placement :: rest) =
      batch :: bondMovieOf glue final window rest := by
  simp [bondMovieOf, hbatch]

@[simp]
theorem normalizedBondMovie_cons_of_none (glue : GluePhysics Label)
    (final : RawAssembly d (GluePort Label)) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {S : System d Label} (placement : S.Placement)
    (rest : List S.Placement)
    (hbatch : bondBatchOf glue final (window.translate translation)
      placement = none) :
    normalizedBondMovie glue final window translation (placement :: rest) =
      normalizedBondMovie glue final window translation rest := by
  simp [normalizedBondMovie, Movies.translate, bondMovieOf, hbatch]

@[simp]
theorem normalizedBondMovie_cons_of_some (glue : GluePhysics Label)
    (final : RawAssembly d (GluePort Label)) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {S : System d Label} (placement : S.Placement)
    (rest : List S.Placement) (batch : Batch d Label)
    (hbatch : bondBatchOf glue final (window.translate translation)
      placement = some batch) :
    normalizedBondMovie glue final window translation (placement :: rest) =
      batch.translate (-translation) ::
        normalizedBondMovie glue final window translation rest := by
  simp [normalizedBondMovie, Movies.translate, bondMovieOf, hbatch]

/-- No positive final boundary bond is owned by a seed tile.  Requiring this
for every oriented boundary face covers both endpoints by the mate closure of
the derived boundary.  The paper's negative application uses windows far from
the seed. -/
def SeedBondClear (S : System d Label) (final : S.State)
    (window : Geometry.Window d) : Prop :=
  ∀ face, face ∈ window.boundary →
    PositiveBond S.glue.interactionLaw final.1 face →
      S.seed face.cell = none

/-- Lift an already matched source/target seed endpoint into the target current
state.  Full seeded-movie equality supplies the target seed tile and port
agreement; this predicate records only their persistence during scheduling. -/
def SeedEndpointTransfer (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d) (sourceFinal targetCurrent : S.State) :
    Prop :=
  ∀ {q : Geometry.Position d}
      {sourceTile targetTile : TileType d (GluePort Label)}
      (direction : Geometry.Direction d),
    sourceFinal.1 q = some sourceTile →
      Geometry.Face.based q direction ∈ window.boundary →
        PositiveBond S.glue.interactionLaw sourceFinal.1
            (Geometry.Face.based q direction) →
          S.seed q = some sourceTile →
            S.seed (Geometry.Position.translate translation q) =
                some targetTile →
              targetTile direction = sourceTile direction →
                targetCurrent.1
                    (Geometry.Position.translate translation q) =
                  some targetTile

/-- Any current state containing the anchored seed satisfies seed-endpoint
persistence once full-movie matching has identified the target seed tile. -/
theorem seedEndpointTransfer_of_targetSeed
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d) (sourceFinal targetCurrent : S.State)
    (hseed : Configuration.IsSubconfiguration S.seed targetCurrent.1) :
    SeedEndpointTransfer S window translation sourceFinal targetCurrent := by
  intro q sourceTile targetTile direction _hsourceFinal _hboundary _hpositive
    _hsourceSeed htargetSeed _hport
  exact hseed (Geometry.Position.translate translation q) targetTile
    htargetSeed

/-- Full time-zero movie matching identifies the target seed tile and its
oriented port before persistence lifts that tile into the target current
state. -/
def SeedEndpointMatch (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d) (sourceFinal : S.State) : Prop :=
  ∀ {q : Geometry.Position d}
      {sourceTile : TileType d (GluePort Label)}
      (direction : Geometry.Direction d),
    sourceFinal.1 q = some sourceTile →
      Geometry.Face.based q direction ∈ window.boundary →
        PositiveBond S.glue.interactionLaw sourceFinal.1
            (Geometry.Face.based q direction) →
          S.seed q = some sourceTile →
            ∃ targetTile,
              S.seed (Geometry.Position.translate translation q) =
                  some targetTile ∧
                targetTile direction = sourceTile direction

/-- Equal global and remaining normalized bond movies force every already
present positive boundary endpoint of the left history to be present, with
the same exposed glue, in the current right history.  This is the formal
processed-interface invariant hidden by Figure 3. -/
theorem matched_right_endpoint_of_seedTransfer
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal rightFinal leftCurrent rightCurrent : S.State}
    {leftPlacements rightPlacements leftRemaining rightRemaining :
      List S.Placement}
    (leftOriginal : S.PlacementRun S.seedState leftPlacements leftFinal)
    (rightOriginal : S.PlacementRun S.seedState rightPlacements rightFinal)
    (leftSuffix : S.PlacementRun leftCurrent leftRemaining leftFinal)
    (rightSuffix : S.PlacementRun rightCurrent rightRemaining rightFinal)
    (hglobal : bondMovieOf S.glue leftFinal.1 window leftPlacements =
      normalizedBondMovie S.glue rightFinal.1 window translation
        rightPlacements)
    (hremaining : bondMovieOf S.glue leftFinal.1 window leftRemaining =
      normalizedBondMovie S.glue rightFinal.1 window translation
        rightRemaining)
    (hseedMatch : SeedEndpointMatch S window translation leftFinal)
    (hseedTransfer : SeedEndpointTransfer S window translation leftFinal
      rightCurrent)
    {q : Geometry.Position d}
    {leftTile : TileType d (GluePort Label)}
    (hleftCurrent : leftCurrent.1 q = some leftTile)
    (direction : Geometry.Direction d)
    (hboundary : Geometry.Face.based q direction ∈ window.boundary)
    (hpositive : PositiveBond S.glue.interactionLaw leftFinal.1
      (Geometry.Face.based q direction)) :
    ∃ rightTile,
      rightCurrent.1 (Geometry.Position.translate translation q) =
          some rightTile ∧
        rightTile direction = leftTile direction := by
  have hleftFinal : leftFinal.1 q = some leftTile :=
    leftSuffix.isSubconfiguration S q leftTile hleftCurrent
  rcases leftOriginal.start_value_or_exists_placement S hleftFinal with
    hseedValue | ⟨leftPlacement, hleftMem, hleftPosition, hleftTile⟩
  · rcases hseedMatch direction hleftFinal hboundary hpositive hseedValue with
      ⟨targetTile, htargetSeed, hport⟩
    exact ⟨targetTile,
      hseedTransfer direction hleftFinal hboundary hpositive hseedValue
        htargetSeed hport,
      hport⟩
  · have hleftPlacementEq : leftPlacement =
        ({ position := q, tile := leftTile } : S.Placement) := by
      apply System.Placement.ext
      · exact hleftPosition
      · exact hleftTile
    subst leftPlacement
    let selectedLeft : S.Placement := ⟨q, leftTile⟩
    rcases exists_bondBatchOf_of_positiveBoundaryFace S.glue leftFinal.1
        window selectedLeft direction hleftFinal hboundary hpositive with
      ⟨leftBatch, leftEvent, hleftBatch,
        hleftEventMem, hleftEventSource, hleftEventDirection⟩
    have hleftBatchGlobal : leftBatch ∈
        bondMovieOf S.glue leftFinal.1 window leftPlacements :=
      (mem_bondMovieOf_iff S.glue leftFinal.1 window leftPlacements
        leftBatch).mpr ⟨selectedLeft, hleftMem, hleftBatch⟩
    have hleftBatchNormalized : leftBatch ∈
        normalizedBondMovie S.glue rightFinal.1 window translation
          rightPlacements := by
      rw [← hglobal]
      exact hleftBatchGlobal
    unfold normalizedBondMovie Movies.translate at hleftBatchNormalized
    rcases List.mem_map.mp hleftBatchNormalized with
      ⟨rightBatch, hrightBatchGlobal, hbatchTranslate⟩
    rcases (mem_bondMovieOf_iff S.glue rightFinal.1
        (window.translate translation) rightPlacements rightBatch).mp
        hrightBatchGlobal with
      ⟨rightPlacement, hrightPlacementMem, hrightBatch⟩
    have hleftOwner := bondBatchOf_eq_some_owner S.glue leftFinal.1
      window hleftBatch
    have hrightOwner := bondBatchOf_eq_some_owner S.glue rightFinal.1
      (window.translate translation) hrightBatch
    have hpositionNormalized :
        normalizePosition translation rightPlacement.position = q := by
      calc
        normalizePosition translation rightPlacement.position =
            (rightBatch.translate (-translation)).position := by
              simp [normalizePosition, hrightOwner]
        _ = leftBatch.position := congrArg Batch.position hbatchTranslate
        _ = q := hleftOwner
    have hleftEventInTranslated :
        leftEvent ∈ (rightBatch.translate (-translation)).events := by
      rw [hbatchTranslate]
      exact hleftEventMem
    rcases (by
      simpa [Batch.translate_events] using hleftEventInTranslated) with
      ⟨rightEvent, hrightEventMem, heventTranslate⟩
    have hrightEventFull := event_of_bondBatchOf_eq_some S.glue
      rightFinal.1 (window.translate translation) hrightBatch hrightEventMem
    have hrightEventData :=
      (mem_eventsOf_iff (window.translate translation)
        rightPlacement.position rightPlacement.tile rightEvent).mp
        hrightEventFull.1
    have hleftEventFull := event_of_bondBatchOf_eq_some S.glue
      leftFinal.1 window hleftBatch hleftEventMem
    have hleftEventData :=
      (mem_eventsOf_iff window selectedLeft.position selectedLeft.tile
        leftEvent).mp hleftEventFull.1
    have hrightEventSourceEq : rightEvent.source = rightPlacement.position :=
      hrightEventData.2.1
    have hrightEventDirectionEq : rightEvent.direction = direction := by
      have h := congrArg Event.direction heventTranslate
      simpa [hleftEventDirection] using h
    have hrightEventLabelEq : rightEvent.label = leftEvent.label := by
      have h := congrArg Event.label heventTranslate
      simpa using h
    have hportAgreement : rightPlacement.tile direction =
        leftTile direction := by
      calc
        rightPlacement.tile direction = some rightEvent.label := by
          simpa [hrightEventDirectionEq] using hrightEventData.1
        _ = some leftEvent.label := congrArg some hrightEventLabelEq
        _ = leftTile direction := by
          simpa [selectedLeft, hleftEventDirection] using hleftEventData.1.symm
    have hrightPlacementNotRemaining :
        rightPlacement ∉ rightRemaining := by
      intro hrightRemaining
      have hrightBatchRemaining : rightBatch ∈
          bondMovieOf S.glue rightFinal.1 (window.translate translation)
            rightRemaining :=
        (mem_bondMovieOf_iff S.glue rightFinal.1
          (window.translate translation) rightRemaining rightBatch).mpr
          ⟨rightPlacement, hrightRemaining, hrightBatch⟩
      have hleftBatchRemainingNormalized : leftBatch ∈
          normalizedBondMovie S.glue rightFinal.1 window translation
            rightRemaining := by
        unfold normalizedBondMovie Movies.translate
        exact List.mem_map.mpr
          ⟨rightBatch, hrightBatchRemaining, hbatchTranslate⟩
      have hleftBatchRemaining : leftBatch ∈
          bondMovieOf S.glue leftFinal.1 window leftRemaining := by
        rw [hremaining]
        exact hleftBatchRemainingNormalized
      rcases (mem_bondMovieOf_iff S.glue leftFinal.1 window leftRemaining
          leftBatch).mp hleftBatchRemaining with
        ⟨laterLeft, hlaterMem, hlaterBatch⟩
      have hlaterOwner := bondBatchOf_eq_some_owner S.glue leftFinal.1
        window hlaterBatch
      have hlaterPosition : laterLeft.position = q :=
        hlaterOwner.symm.trans hleftOwner
      exact (leftSuffix.position_ne_of_start_value S hleftCurrent hlaterMem)
        hlaterPosition
    have hrightFinal : rightFinal.1 rightPlacement.position =
        some rightPlacement.tile :=
      rightOriginal.final_value_of_mem S hrightPlacementMem
    have hrightCurrent : rightCurrent.1 rightPlacement.position =
        some rightPlacement.tile := by
      rcases rightSuffix.start_value_or_exists_placement S hrightFinal with
        hcurrent | ⟨laterRight, hlaterMem, hlaterPosition, hlaterTile⟩
      · exact hcurrent
      · have hlaterEq : laterRight = rightPlacement := by
          apply System.Placement.ext
          · exact hlaterPosition
          · exact hlaterTile
        subst laterRight
        exact (hrightPlacementNotRemaining hlaterMem).elim
    have hdenormalized : Geometry.Position.translate translation q =
        rightPlacement.position := by
      rw [← hpositionNormalized]
      exact denormalize_normalizePosition translation rightPlacement.position
    exact ⟨rightPlacement.tile, by simpa [hdenormalized] using hrightCurrent,
      hportAgreement⟩

/-- Symmetric processed-interface invariant, stated in the first window's
normalized frame. -/
theorem matched_left_endpoint_of_seedTransfer
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal rightFinal leftCurrent rightCurrent : S.State}
    {leftPlacements rightPlacements leftRemaining rightRemaining :
      List S.Placement}
    (leftOriginal : S.PlacementRun S.seedState leftPlacements leftFinal)
    (rightOriginal : S.PlacementRun S.seedState rightPlacements rightFinal)
    (leftSuffix : S.PlacementRun leftCurrent leftRemaining leftFinal)
    (rightSuffix : S.PlacementRun rightCurrent rightRemaining rightFinal)
    (hglobal : bondMovieOf S.glue leftFinal.1 window leftPlacements =
      normalizedBondMovie S.glue rightFinal.1 window translation
        rightPlacements)
    (hremaining : bondMovieOf S.glue leftFinal.1 window leftRemaining =
      normalizedBondMovie S.glue rightFinal.1 window translation
        rightRemaining)
    (hseedMatch : SeedEndpointMatch S (window.translate translation)
      (-translation) rightFinal)
    (hseedTransfer : SeedEndpointTransfer S
      (window.translate translation) (-translation) rightFinal leftCurrent)
    {q : Geometry.Position d}
    {rightTile : TileType d (GluePort Label)}
    (hrightCurrent : rightCurrent.1 q = some rightTile)
    (direction : Geometry.Direction d)
    (hboundary : Geometry.Face.based q direction ∈
      (window.translate translation).boundary)
    (hpositive : PositiveBond S.glue.interactionLaw rightFinal.1
      (Geometry.Face.based q direction)) :
    ∃ leftTile,
      leftCurrent.1 (normalizePosition translation q) = some leftTile ∧
        leftTile direction = rightTile direction := by
  have hglobalSwap :
      bondMovieOf S.glue rightFinal.1 (window.translate translation)
          rightPlacements =
        normalizedBondMovie S.glue leftFinal.1
          (window.translate translation) (-translation) leftPlacements := by
    have hinverse := congrArg (Movies.translate translation) hglobal
    unfold normalizedBondMovie at hinverse ⊢
    simpa using hinverse.symm
  have hremainingSwap :
      bondMovieOf S.glue rightFinal.1 (window.translate translation)
          rightRemaining =
        normalizedBondMovie S.glue leftFinal.1
          (window.translate translation) (-translation) leftRemaining := by
    have hinverse := congrArg (Movies.translate translation) hremaining
    unfold normalizedBondMovie at hinverse ⊢
    simpa using hinverse.symm
  simpa [normalizePosition] using
    matched_right_endpoint_of_seedTransfer S (window.translate translation)
      (-translation)
      rightOriginal leftOriginal rightSuffix leftSuffix
      hglobalSwap hremainingSwap hseedMatch hseedTransfer hrightCurrent direction
      hboundary hpositive

/-- A retained left placement remains legal in the hybrid.  Same-shore
support is copied literally; every positive cross-window support endpoint is
supplied by `matched_right_endpoint`. -/
theorem canAttach_hybrid_left_of_seedTransfer
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal rightFinal leftCurrent rightCurrent hybrid : S.State}
    {leftPlacements rightPlacements rightRemaining leftTail :
      List S.Placement}
    (leftOriginal : S.PlacementRun S.seedState leftPlacements leftFinal)
    (rightOriginal : S.PlacementRun S.seedState rightPlacements rightFinal)
    {placement : S.Placement}
    (henabled : S.CanAttach leftCurrent placement.position placement.tile)
    (leftTailRun : S.PlacementRun
      (S.attachState leftCurrent placement.position placement.tile henabled)
      leftTail leftFinal)
    (leftSuffix : S.PlacementRun leftCurrent
      (placement :: leftTail) leftFinal)
    (rightSuffix : S.PlacementRun rightCurrent rightRemaining rightFinal)
    (hglobal : bondMovieOf S.glue leftFinal.1 window leftPlacements =
      normalizedBondMovie S.glue rightFinal.1 window translation
        rightPlacements)
    (hremaining : bondMovieOf S.glue leftFinal.1 window
        (placement :: leftTail) =
      normalizedBondMovie S.glue rightFinal.1 window translation
        rightRemaining)
    (hseedMatch : SeedEndpointMatch S window translation leftFinal)
    (hseedTransfer : SeedEndpointTransfer S window translation leftFinal
      rightCurrent)
    (hhybrid : hybrid.1 = hybridRaw window translation
      leftCurrent.1 rightCurrent.1)
    (hside : window placement.position = false) :
    S.CanAttach hybrid placement.position placement.tile := by
  refine ⟨henabled.1, ?_⟩
  apply henabled.2.of_contribution_le
  · change hybrid.1 placement.position = none
    rw [hhybrid, hybridRaw_of_false _ _ _ _ hside]
    exact henabled.2.1
  · intro direction
    let neighborPosition := Geometry.Position.translate direction.step
      placement.position
    cases hneighborSide : window neighborPosition with
    | false =>
        rw [hhybrid]
        exact le_of_eq (contribution_hybridRaw_left_of_sameSide S.glue
          window translation leftCurrent.1 rightCurrent.1
          placement.position placement.tile direction hneighborSide).symm
    | true =>
        by_cases hsupport : 0 < contribution S.glue.interactionLaw
            leftCurrent.1 placement.position placement.tile direction
        · rcases exists_neighbor_of_contribution_pos hsupport with
            ⟨leftNeighbor, hleftNeighbor⟩
          let face := Geometry.Face.based placement.position direction
          have hboundaryFace : face ∈ window.boundary := by
            change window placement.position ≠ window neighborPosition
            simp [hside, hneighborSide]
          have hpositiveAfter : PositiveBond S.glue.interactionLaw
              (S.attachState leftCurrent placement.position placement.tile
                henabled).1 face := by
            unfold PositiveBond
            rw [S.attachState_val,
              faceStrength_place_at S.glue.interactionLaw]
            exact hsupport
          have hpositiveFinal : PositiveBond S.glue.interactionLaw
              leftFinal.1 face :=
            hpositiveAfter.mono (leftTailRun.isSubconfiguration S)
          have hfaceMate : face.mate =
              Geometry.Face.based neighborPosition direction.opposite := rfl
          have hboundaryMate : Geometry.Face.based neighborPosition
              direction.opposite ∈ window.boundary := by
            have := (Geometry.Window.mate_mem_boundary_iff window face).mpr
              hboundaryFace
            rw [← hfaceMate]
            exact this
          have hpositiveMate : PositiveBond S.glue.interactionLaw leftFinal.1
              (Geometry.Face.based neighborPosition direction.opposite) := by
            have := (positiveBond_mate_iff S.glue.interactionLaw
              leftFinal.1 face).mpr hpositiveFinal
            rw [← hfaceMate]
            exact this
          rcases matched_right_endpoint_of_seedTransfer S window translation
              leftOriginal
              rightOriginal leftSuffix rightSuffix hglobal hremaining
              hseedMatch hseedTransfer hleftNeighbor direction.opposite
              hboundaryMate
              hpositiveMate with
            ⟨rightNeighbor, hrightNeighbor, hportAgreement⟩
          have hhybridNeighbor :
              (hybridRaw window translation leftCurrent.1 rightCurrent.1)
                  neighborPosition = some rightNeighbor := by
            rw [hybridRaw_of_true _ _ _ _ hneighborSide]
            simpa [Configuration.translate, Geometry.Position.translate,
              neighborPosition, add_comm] using hrightNeighbor
          rw [hhybrid]
          unfold contribution
          rw [hleftNeighbor, hhybridNeighbor]
          unfold bondStrength
          simp only
          rw [hportAgreement]
        · have hzero : contribution S.glue.interactionLaw leftCurrent.1
              placement.position placement.tile direction = 0 :=
            Nat.eq_zero_of_not_pos hsupport
          rw [hzero]
          exact Nat.zero_le _

/-- Symmetric legality transfer for a retained right placement, expressed at
its normalized position in the first window's coordinate frame. -/
theorem canAttach_hybrid_right_of_seedTransfer
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal rightFinal leftCurrent rightCurrent hybrid : S.State}
    {leftPlacements rightPlacements leftRemaining rightTail :
      List S.Placement}
    (leftOriginal : S.PlacementRun S.seedState leftPlacements leftFinal)
    (rightOriginal : S.PlacementRun S.seedState rightPlacements rightFinal)
    (leftSuffix : S.PlacementRun leftCurrent leftRemaining leftFinal)
    {placement : S.Placement}
    (henabled : S.CanAttach rightCurrent placement.position placement.tile)
    (rightTailRun : S.PlacementRun
      (S.attachState rightCurrent placement.position placement.tile henabled)
      rightTail rightFinal)
    (rightSuffix : S.PlacementRun rightCurrent
      (placement :: rightTail) rightFinal)
    (hglobal : bondMovieOf S.glue leftFinal.1 window leftPlacements =
      normalizedBondMovie S.glue rightFinal.1 window translation
        rightPlacements)
    (hremaining : bondMovieOf S.glue leftFinal.1 window leftRemaining =
      normalizedBondMovie S.glue rightFinal.1 window translation
        (placement :: rightTail))
    (hseedMatch : SeedEndpointMatch S (window.translate translation)
      (-translation) rightFinal)
    (hseedTransfer : SeedEndpointTransfer S
      (window.translate translation) (-translation) rightFinal leftCurrent)
    (hhybrid : hybrid.1 = hybridRaw window translation
      leftCurrent.1 rightCurrent.1)
    (hside : (window.translate translation) placement.position = true) :
    S.CanAttach hybrid (normalizePosition translation placement.position)
      placement.tile := by
  let normalized := normalizePosition translation placement.position
  have hnormalizedSide : window normalized = true := by
    simpa [Geometry.Window.translate, normalized, normalizePosition,
      Geometry.Position.translate, sub_eq_add_neg, add_comm] using hside
  have htranslatedEnabled : EnabledAt S.temperature S.glue.interactionLaw
      (rightCurrent.1.translate (-translation)) normalized placement.tile := by
    simpa [normalized, normalizePosition] using
      (enabledAt_translate_iff S.temperature S.glue.interactionLaw
        rightCurrent.1 (-translation) placement.position placement.tile).mpr
        henabled.2
  refine ⟨henabled.1, ?_⟩
  apply htranslatedEnabled.of_contribution_le
  · change hybrid.1 normalized = none
    rw [hhybrid, hybridRaw_of_true _ _ _ _ hnormalizedSide]
    exact htranslatedEnabled.1
  · intro direction
    let rightNeighbor := Geometry.Position.translate direction.step
      placement.position
    let normalizedNeighbor := Geometry.Position.translate direction.step
      normalized
    have hnormalizeNeighbor : normalizePosition translation rightNeighbor =
        normalizedNeighbor := by
      exact Geometry.Position.translate_commute (-translation) direction.step
        placement.position
    cases hneighborSide : window normalizedNeighbor with
    | true =>
        rw [hhybrid]
        unfold contribution
        rw [hybridRaw_of_true _ _ _ _ hneighborSide]
    | false =>
        by_cases hsupport : 0 < contribution S.glue.interactionLaw
            (rightCurrent.1.translate (-translation)) normalized
              placement.tile direction
        · have hsupportOriginal : 0 < contribution S.glue.interactionLaw
              rightCurrent.1 placement.position placement.tile direction := by
            rw [← contribution_translate S.glue.interactionLaw
              rightCurrent.1 (-translation) placement.position
              placement.tile direction]
            simpa [normalized, normalizePosition] using hsupport
          rcases exists_neighbor_of_contribution_pos hsupportOriginal with
            ⟨rightNeighborTile, hrightNeighbor⟩
          have hneighborRightSide :
              (window.translate translation) rightNeighbor = false := by
            have htranslated := Geometry.Window.translate_apply translation
              window (normalizePosition translation rightNeighbor)
            rw [denormalize_normalizePosition] at htranslated
            rw [hnormalizeNeighbor] at htranslated
            exact htranslated.trans hneighborSide
          let face := Geometry.Face.based placement.position direction
          have hboundaryFace : face ∈
              (window.translate translation).boundary := by
            change (window.translate translation) placement.position ≠
              (window.translate translation) rightNeighbor
            simp [hside, hneighborRightSide]
          have hpositiveAfter : PositiveBond S.glue.interactionLaw
              (S.attachState rightCurrent placement.position placement.tile
                henabled).1 face := by
            unfold PositiveBond
            rw [S.attachState_val,
              faceStrength_place_at S.glue.interactionLaw]
            exact hsupportOriginal
          have hpositiveFinal : PositiveBond S.glue.interactionLaw
              rightFinal.1 face :=
            hpositiveAfter.mono (rightTailRun.isSubconfiguration S)
          have hfaceMate : face.mate =
              Geometry.Face.based rightNeighbor direction.opposite := rfl
          have hboundaryMate : Geometry.Face.based rightNeighbor
              direction.opposite ∈
                (window.translate translation).boundary := by
            have := (Geometry.Window.mate_mem_boundary_iff
              (window.translate translation) face).mpr hboundaryFace
            rw [← hfaceMate]
            exact this
          have hpositiveMate : PositiveBond S.glue.interactionLaw rightFinal.1
              (Geometry.Face.based rightNeighbor direction.opposite) := by
            have := (positiveBond_mate_iff S.glue.interactionLaw
              rightFinal.1 face).mpr hpositiveFinal
            rw [← hfaceMate]
            exact this
          rcases matched_left_endpoint_of_seedTransfer S window translation
              leftOriginal
              rightOriginal leftSuffix rightSuffix hglobal hremaining
              hseedMatch hseedTransfer hrightNeighbor direction.opposite
              hboundaryMate
              hpositiveMate with
            ⟨leftNeighborTile, hleftNeighbor, hportAgreement⟩
          have hleftNeighborNormalized :
              leftCurrent.1 normalizedNeighbor = some leftNeighborTile := by
            rw [← hnormalizeNeighbor]
            exact hleftNeighbor
          have hhybridNeighbor :
              (hybridRaw window translation leftCurrent.1 rightCurrent.1)
                  normalizedNeighbor = some leftNeighborTile := by
            rw [hybridRaw_of_false _ _ _ _ hneighborSide]
            exact hleftNeighborNormalized
          have hrightNeighborTranslated :
              rightCurrent.1.translate (-translation) normalizedNeighbor =
                some rightNeighborTile := by
            rw [← hnormalizeNeighbor]
            exact Configuration.translate_apply (-translation)
              rightCurrent.1 rightNeighbor
              |>.trans hrightNeighbor
          rw [hhybrid]
          unfold contribution
          rw [hrightNeighborTranslated, hhybridNeighbor]
          unfold bondStrength
          simp only
          rw [hportAgreement]
        · have hzero : contribution S.glue.interactionLaw
              (rightCurrent.1.translate (-translation)) normalized
                placement.tile direction = 0 :=
            Nat.eq_zero_of_not_pos hsupport
          rw [hzero]
          exact Nat.zero_le _

/-- Flush a right suffix after the left history is exhausted.  Equality with
the empty remaining left movie forces every surviving right batch to be
empty, so retained right placements use only same-shore support. -/
theorem finiteSplice_right_of_left_done_with_seedInterface
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal rightFinal rightCurrent hybrid : S.State}
    {leftPlacements rightPlacements rightRemaining : List S.Placement}
    (leftOriginal : S.PlacementRun S.seedState leftPlacements leftFinal)
    (rightOriginal : S.PlacementRun S.seedState rightPlacements rightFinal)
    (rightSuffix : S.PlacementRun rightCurrent rightRemaining rightFinal)
    (hglobal : bondMovieOf S.glue leftFinal.1 window leftPlacements =
      normalizedBondMovie S.glue rightFinal.1 window translation
        rightPlacements)
    (hremaining : bondMovieOf S.glue leftFinal.1 window
        ([] : List S.Placement) =
      normalizedBondMovie S.glue rightFinal.1 window translation
        rightRemaining)
    (hseedMatch : SeedEndpointMatch S (window.translate translation)
      (-translation) rightFinal)
    (hseedTransfer : SeedEndpointTransfer S
      (window.translate translation) (-translation) rightFinal leftFinal)
    (hhybrid : hybrid.1 = hybridRaw window translation
      leftFinal.1 rightCurrent.1) :
    ∃ finish : S.State,
      S.FiniteProduces hybrid finish ∧
        finish.1 = hybridRaw window translation leftFinal.1 rightFinal.1 := by
  induction rightSuffix generalizing hybrid with
  | nil =>
      exact ⟨hybrid, Relation.ReflTransGen.refl, hhybrid⟩
  | @cons rightCurrent rightFinal placement rest enabled tail ih =>
      have hbatch : bondBatchOf S.glue rightFinal.1
          (window.translate translation) placement = none := by
        cases h : bondBatchOf S.glue rightFinal.1
            (window.translate translation) placement with
        | none => rfl
        | some batch =>
            have himpossible := hremaining
            rw [normalizedBondMovie_cons_of_some S.glue rightFinal.1
              window translation placement rest batch h] at himpossible
            simp [bondMovieOf] at himpossible
      have hremainingTail : bondMovieOf S.glue leftFinal.1 window
          ([] : List S.Placement) =
          normalizedBondMovie S.glue rightFinal.1 window translation rest := by
        rw [normalizedBondMovie_cons_of_none S.glue rightFinal.1
          window translation placement rest hbatch] at hremaining
        exact hremaining
      cases hside : (window.translate translation) placement.position with
      | false =>
          have hhybridTail : hybrid.1 = hybridRaw window translation
              leftFinal.1
                (S.attachState rightCurrent placement.position placement.tile
                  enabled).1 := by
            calc
              hybrid.1 = hybridRaw window translation leftFinal.1
                  rightCurrent.1 := hhybrid
              _ = hybridRaw window translation leftFinal.1
                  (rightCurrent.1.place placement.position placement.tile) :=
                (hybridRaw_place_right_ignored window translation leftFinal.1
                  rightCurrent.1 placement.position placement.tile hside).symm
              _ = hybridRaw window translation leftFinal.1
                  (S.attachState rightCurrent placement.position placement.tile
                    enabled).1 := by rw [S.attachState_val]
          exact ih rightOriginal hglobal hremainingTail hseedMatch
            hseedTransfer hhybridTail
      | true =>
          have hattach := canAttach_hybrid_right_of_seedTransfer S window
            translation
            leftOriginal rightOriginal (System.PlacementRun.nil leftFinal)
            enabled tail (System.PlacementRun.cons enabled tail)
            hglobal hremaining hseedMatch hseedTransfer hhybrid hside
          let next := S.attachState hybrid
            (normalizePosition translation placement.position)
            placement.tile hattach
          have hhybridNext : next.1 = hybridRaw window translation
              leftFinal.1
                (S.attachState rightCurrent placement.position placement.tile
                  enabled).1 := by
            calc
              next.1 = hybrid.1.place
                  (normalizePosition translation placement.position)
                  placement.tile := by
                exact S.attachState_val hybrid _ _ hattach
              _ = (hybridRaw window translation leftFinal.1
                  rightCurrent.1).place
                    (normalizePosition translation placement.position)
                    placement.tile := congrArg
                      (fun raw => raw.place
                        (normalizePosition translation placement.position)
                        placement.tile) hhybrid
              _ = hybridRaw window translation leftFinal.1
                  (rightCurrent.1.place placement.position placement.tile) :=
                (hybridRaw_place_right window translation leftFinal.1
                  rightCurrent.1 placement.position placement.tile hside).symm
              _ = hybridRaw window translation leftFinal.1
                  (S.attachState rightCurrent placement.position placement.tile
                    enabled).1 := by rw [S.attachState_val]
          rcases ih rightOriginal hglobal hremainingTail hseedMatch
              hseedTransfer
              hhybridNext with
            ⟨finish, hnextFinish, hfinish⟩
          have hstep : S.OneStep hybrid next :=
            S.canAttach_oneStep hybrid _ _ hattach
          exact ⟨finish,
            (Relation.ReflTransGen.single hstep).trans hnextFinish, hfinish⟩

/-- Batch-synchronized finite merge from arbitrary source suffixes satisfying
the exact hybrid and remaining-movie invariants.  The two endpoint-match
arguments describe the time-zero interface, while the transfer builders use
the seed-subconfiguration invariants to persist matched seed tiles into the
current source states. -/
theorem finiteSplice_from_with_seedInterface
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal rightFinal leftCurrent rightCurrent hybrid : S.State}
    {leftPlacements rightPlacements leftRemaining rightRemaining :
      List S.Placement}
    (leftOriginal : S.PlacementRun S.seedState leftPlacements leftFinal)
    (rightOriginal : S.PlacementRun S.seedState rightPlacements rightFinal)
    (leftSuffix : S.PlacementRun leftCurrent leftRemaining leftFinal)
    (rightSuffix : S.PlacementRun rightCurrent rightRemaining rightFinal)
    (hglobal : bondMovieOf S.glue leftFinal.1 window leftPlacements =
      normalizedBondMovie S.glue rightFinal.1 window translation
        rightPlacements)
    (hremaining : bondMovieOf S.glue leftFinal.1 window leftRemaining =
      normalizedBondMovie S.glue rightFinal.1 window translation
        rightRemaining)
    (hseedMatchLeft : SeedEndpointMatch S window translation leftFinal)
    (hseedMatchRight : SeedEndpointMatch S (window.translate translation)
      (-translation) rightFinal)
    (htransferRight : ∀ {targetCurrent : S.State},
      Configuration.IsSubconfiguration S.seed targetCurrent.1 →
        SeedEndpointTransfer S window translation leftFinal targetCurrent)
    (htransferLeft : ∀ {targetCurrent : S.State},
      Configuration.IsSubconfiguration S.seed targetCurrent.1 →
        SeedEndpointTransfer S (window.translate translation) (-translation)
          rightFinal targetCurrent)
    (hseedLeftCurrent :
      Configuration.IsSubconfiguration S.seed leftCurrent.1)
    (hseedRightCurrent :
      Configuration.IsSubconfiguration S.seed rightCurrent.1)
    (hhybrid : hybrid.1 = hybridRaw window translation
      leftCurrent.1 rightCurrent.1) :
    ∃ finish : S.State,
      S.FiniteProduces hybrid finish ∧
        finish.1 = hybridRaw window translation leftFinal.1 rightFinal.1 := by
  induction leftSuffix generalizing rightCurrent hybrid rightRemaining with
  | nil =>
      exact finiteSplice_right_of_left_done_with_seedInterface S window
        translation
        leftOriginal rightOriginal rightSuffix hglobal hremaining
        hseedMatchRight (htransferLeft hseedLeftCurrent) hhybrid
  | @cons leftCurrent leftFinal placement leftRest leftEnabled leftTail leftIH =>
      have hseedLeftNext : Configuration.IsSubconfiguration S.seed
          (S.attachState leftCurrent placement.position placement.tile
            leftEnabled).1 :=
        hseedLeftCurrent.trans
          (S.canAttach_oneStep leftCurrent placement.position placement.tile
            leftEnabled).isSubconfiguration
      cases hleftBatchEq : bondBatchOf S.glue leftFinal.1 window placement with
      | none =>
          have hremainingTail : bondMovieOf S.glue leftFinal.1 window leftRest =
              normalizedBondMovie S.glue rightFinal.1 window translation
                rightRemaining := by
            rw [bondMovieOf_cons_of_none S.glue leftFinal.1 window placement
              leftRest hleftBatchEq] at hremaining
            exact hremaining
          cases hleftSide : window placement.position with
          | false =>
              have hattach := canAttach_hybrid_left_of_seedTransfer S window
                translation
                leftOriginal rightOriginal leftEnabled leftTail
                (System.PlacementRun.cons leftEnabled leftTail) rightSuffix
                hglobal hremaining hseedMatchLeft
                (htransferRight hseedRightCurrent) hhybrid hleftSide
              let next := S.attachState hybrid placement.position
                placement.tile hattach
              have hhybridNext : next.1 = hybridRaw window translation
                  (S.attachState leftCurrent placement.position placement.tile
                    leftEnabled).1 rightCurrent.1 := by
                calc
                  next.1 = hybrid.1.place placement.position placement.tile :=
                    S.attachState_val hybrid _ _ hattach
                  _ = (hybridRaw window translation leftCurrent.1
                      rightCurrent.1).place placement.position placement.tile :=
                    congrArg (fun raw => raw.place placement.position
                      placement.tile) hhybrid
                  _ = hybridRaw window translation
                      (leftCurrent.1.place placement.position placement.tile)
                      rightCurrent.1 :=
                    (hybridRaw_place_left window translation leftCurrent.1
                      rightCurrent.1 placement.position placement.tile
                      hleftSide).symm
                  _ = hybridRaw window translation
                      (S.attachState leftCurrent placement.position placement.tile
                        leftEnabled).1 rightCurrent.1 := by
                    rw [S.attachState_val]
              rcases leftIH leftOriginal rightSuffix hglobal hremainingTail
                  hseedMatchLeft htransferRight hseedLeftNext
                  hseedRightCurrent hhybridNext with
                ⟨finish, hnextFinish, hfinish⟩
              have hstep : S.OneStep hybrid next :=
                S.canAttach_oneStep hybrid _ _ hattach
              exact ⟨finish,
                (Relation.ReflTransGen.single hstep).trans hnextFinish,
                hfinish⟩
          | true =>
              have hhybridTail : hybrid.1 = hybridRaw window translation
                  (S.attachState leftCurrent placement.position placement.tile
                    leftEnabled).1 rightCurrent.1 := by
                calc
                  hybrid.1 = hybridRaw window translation leftCurrent.1
                      rightCurrent.1 := hhybrid
                  _ = hybridRaw window translation
                      (leftCurrent.1.place placement.position placement.tile)
                      rightCurrent.1 :=
                    (hybridRaw_place_left_ignored window translation
                      leftCurrent.1 rightCurrent.1 placement.position
                      placement.tile hleftSide).symm
                  _ = hybridRaw window translation
                      (S.attachState leftCurrent placement.position placement.tile
                        leftEnabled).1 rightCurrent.1 := by
                    rw [S.attachState_val]
              exact leftIH leftOriginal rightSuffix hglobal hremainingTail
                hseedMatchLeft htransferRight hseedLeftNext
                hseedRightCurrent hhybridTail
      | some leftBatch =>
          induction rightSuffix generalizing hybrid with
          | nil =>
              have himpossible := hremaining
              rw [bondMovieOf_cons_of_some S.glue leftFinal.1 window
                placement leftRest leftBatch hleftBatchEq] at himpossible
              simp [normalizedBondMovie, bondMovieOf, Movies.translate] at himpossible
          | @cons rightCurrent rightFinal rightPlacement rightRest
              rightEnabled rightTail rightIH =>
              have hseedRightNext : Configuration.IsSubconfiguration S.seed
                  (S.attachState rightCurrent rightPlacement.position
                    rightPlacement.tile rightEnabled).1 :=
                hseedRightCurrent.trans
                  (S.canAttach_oneStep rightCurrent rightPlacement.position
                    rightPlacement.tile rightEnabled).isSubconfiguration
              cases hrightBatchEq : bondBatchOf S.glue rightFinal.1
                  (window.translate translation) rightPlacement with
              | none =>
                  have hremainingRightTail :
                      bondMovieOf S.glue leftFinal.1 window
                          (placement :: leftRest) =
                        normalizedBondMovie S.glue rightFinal.1 window
                          translation rightRest := by
                    rw [normalizedBondMovie_cons_of_none S.glue rightFinal.1
                      window translation rightPlacement rightRest
                      hrightBatchEq] at hremaining
                    exact hremaining
                  cases hrightSide :
                      (window.translate translation) rightPlacement.position with
                  | false =>
                      have hhybridTail : hybrid.1 =
                          hybridRaw window translation leftCurrent.1
                            (S.attachState rightCurrent rightPlacement.position
                              rightPlacement.tile rightEnabled).1 := by
                        calc
                          hybrid.1 = hybridRaw window translation leftCurrent.1
                              rightCurrent.1 := hhybrid
                          _ = hybridRaw window translation leftCurrent.1
                              (rightCurrent.1.place rightPlacement.position
                                rightPlacement.tile) :=
                            (hybridRaw_place_right_ignored window translation
                              leftCurrent.1 rightCurrent.1
                              rightPlacement.position rightPlacement.tile
                              hrightSide).symm
                          _ = hybridRaw window translation leftCurrent.1
                              (S.attachState rightCurrent rightPlacement.position
                                rightPlacement.tile rightEnabled).1 := by
                            rw [S.attachState_val]
                      exact rightIH rightOriginal hseedMatchRight htransferLeft
                        leftIH hglobal hremainingRightTail hseedRightNext
                        hhybridTail
                  | true =>
                      have hattach :=
                        canAttach_hybrid_right_of_seedTransfer S window
                        translation leftOriginal rightOriginal
                        (System.PlacementRun.cons leftEnabled leftTail)
                        rightEnabled rightTail
                        (System.PlacementRun.cons rightEnabled rightTail)
                        hglobal hremaining hseedMatchRight
                        (htransferLeft hseedLeftCurrent) hhybrid hrightSide
                      let next := S.attachState hybrid
                        (normalizePosition translation rightPlacement.position)
                        rightPlacement.tile hattach
                      have hhybridNext : next.1 =
                          hybridRaw window translation leftCurrent.1
                            (S.attachState rightCurrent rightPlacement.position
                              rightPlacement.tile rightEnabled).1 := by
                        calc
                          next.1 = hybrid.1.place
                              (normalizePosition translation
                                rightPlacement.position) rightPlacement.tile :=
                            S.attachState_val hybrid _ _ hattach
                          _ = (hybridRaw window translation leftCurrent.1
                              rightCurrent.1).place
                                (normalizePosition translation
                                  rightPlacement.position) rightPlacement.tile :=
                            congrArg (fun raw => raw.place
                              (normalizePosition translation
                                rightPlacement.position) rightPlacement.tile)
                              hhybrid
                          _ = hybridRaw window translation leftCurrent.1
                              (rightCurrent.1.place rightPlacement.position
                                rightPlacement.tile) :=
                            (hybridRaw_place_right window translation
                              leftCurrent.1 rightCurrent.1
                              rightPlacement.position rightPlacement.tile
                              hrightSide).symm
                          _ = hybridRaw window translation leftCurrent.1
                              (S.attachState rightCurrent rightPlacement.position
                                rightPlacement.tile rightEnabled).1 := by
                            rw [S.attachState_val]
                      rcases rightIH rightOriginal hseedMatchRight htransferLeft
                          leftIH hglobal hremainingRightTail hseedRightNext
                          hhybridNext with
                        ⟨finish, hnextFinish, hfinish⟩
                      have hstep : S.OneStep hybrid next :=
                        S.canAttach_oneStep hybrid _ _ hattach
                      exact ⟨finish,
                        (Relation.ReflTransGen.single hstep).trans hnextFinish,
                        hfinish⟩
              | some rightBatch =>
                  have hheads := hremaining
                  rw [bondMovieOf_cons_of_some S.glue leftFinal.1 window
                    placement leftRest leftBatch hleftBatchEq,
                    normalizedBondMovie_cons_of_some S.glue rightFinal.1
                      window translation rightPlacement rightRest rightBatch
                      hrightBatchEq] at hheads
                  have hbatchMatch : leftBatch =
                      rightBatch.translate (-translation) :=
                    List.cons.inj hheads |>.1
                  have hremainingTails :
                      bondMovieOf S.glue leftFinal.1 window leftRest =
                        normalizedBondMovie S.glue rightFinal.1 window
                          translation rightRest :=
                    List.cons.inj hheads |>.2
                  have hleftOwner := bondBatchOf_eq_some_owner S.glue
                    leftFinal.1 window hleftBatchEq
                  have hrightOwner := bondBatchOf_eq_some_owner S.glue
                    rightFinal.1 (window.translate translation) hrightBatchEq
                  have hpositionMatch : normalizePosition translation
                      rightPlacement.position = placement.position := by
                    calc
                      normalizePosition translation rightPlacement.position =
                          (rightBatch.translate (-translation)).position := by
                            simp [normalizePosition, hrightOwner]
                      _ = leftBatch.position := congrArg Batch.position
                        hbatchMatch.symm
                      _ = placement.position := hleftOwner
                  have hsideMatch :
                      (window.translate translation) rightPlacement.position =
                        window placement.position := by
                    have htranslated := Geometry.Window.translate_apply
                      translation window
                        (normalizePosition translation rightPlacement.position)
                    rw [denormalize_normalizePosition] at htranslated
                    rw [hpositionMatch] at htranslated
                    exact htranslated
                  cases hleftSide : window placement.position with
                  | false =>
                      have hrightSide : (window.translate translation)
                          rightPlacement.position = false :=
                        hsideMatch.trans hleftSide
                      have hattach :=
                        canAttach_hybrid_left_of_seedTransfer S window
                        translation leftOriginal rightOriginal leftEnabled leftTail
                        (System.PlacementRun.cons leftEnabled leftTail)
                        (System.PlacementRun.cons rightEnabled rightTail)
                        hglobal hremaining hseedMatchLeft
                        (htransferRight hseedRightCurrent) hhybrid hleftSide
                      let next := S.attachState hybrid placement.position
                        placement.tile hattach
                      have hhybridNext : next.1 = hybridRaw window translation
                          (S.attachState leftCurrent placement.position
                            placement.tile leftEnabled).1
                          (S.attachState rightCurrent rightPlacement.position
                            rightPlacement.tile rightEnabled).1 := by
                        calc
                          next.1 = hybrid.1.place placement.position
                              placement.tile :=
                            S.attachState_val hybrid _ _ hattach
                          _ = (hybridRaw window translation leftCurrent.1
                              rightCurrent.1).place placement.position
                                placement.tile :=
                            congrArg (fun raw => raw.place placement.position
                              placement.tile) hhybrid
                          _ = hybridRaw window translation
                              (leftCurrent.1.place placement.position
                                placement.tile) rightCurrent.1 :=
                            (hybridRaw_place_left window translation
                              leftCurrent.1 rightCurrent.1 placement.position
                              placement.tile hleftSide).symm
                          _ = hybridRaw window translation
                              (leftCurrent.1.place placement.position
                                placement.tile)
                              (rightCurrent.1.place rightPlacement.position
                                rightPlacement.tile) :=
                            (hybridRaw_place_right_ignored window translation
                              (leftCurrent.1.place placement.position
                                placement.tile) rightCurrent.1
                              rightPlacement.position rightPlacement.tile
                              hrightSide).symm
                          _ = hybridRaw window translation
                              (S.attachState leftCurrent placement.position
                                placement.tile leftEnabled).1
                              (S.attachState rightCurrent rightPlacement.position
                                rightPlacement.tile rightEnabled).1 := by
                            rw [S.attachState_val, S.attachState_val]
                      rcases leftIH leftOriginal rightTail hglobal
                          hremainingTails hseedMatchLeft htransferRight
                          hseedLeftNext hseedRightNext hhybridNext with
                        ⟨finish, hnextFinish, hfinish⟩
                      have hstep : S.OneStep hybrid next :=
                        S.canAttach_oneStep hybrid _ _ hattach
                      exact ⟨finish,
                        (Relation.ReflTransGen.single hstep).trans hnextFinish,
                        hfinish⟩
                  | true =>
                      have hrightSide : (window.translate translation)
                          rightPlacement.position = true :=
                        hsideMatch.trans hleftSide
                      have hattach :=
                        canAttach_hybrid_right_of_seedTransfer S window
                        translation leftOriginal rightOriginal
                        (System.PlacementRun.cons leftEnabled leftTail)
                        rightEnabled rightTail
                        (System.PlacementRun.cons rightEnabled rightTail)
                        hglobal hremaining hseedMatchRight
                        (htransferLeft hseedLeftCurrent) hhybrid hrightSide
                      let next := S.attachState hybrid
                        (normalizePosition translation rightPlacement.position)
                        rightPlacement.tile hattach
                      have hhybridNext : next.1 = hybridRaw window translation
                          (S.attachState leftCurrent placement.position
                            placement.tile leftEnabled).1
                          (S.attachState rightCurrent rightPlacement.position
                            rightPlacement.tile rightEnabled).1 := by
                        calc
                          next.1 = hybrid.1.place
                              (normalizePosition translation
                                rightPlacement.position) rightPlacement.tile :=
                            S.attachState_val hybrid _ _ hattach
                          _ = (hybridRaw window translation leftCurrent.1
                              rightCurrent.1).place
                                (normalizePosition translation
                                  rightPlacement.position) rightPlacement.tile :=
                            congrArg (fun raw => raw.place
                              (normalizePosition translation
                                rightPlacement.position) rightPlacement.tile)
                              hhybrid
                          _ = hybridRaw window translation leftCurrent.1
                              (rightCurrent.1.place rightPlacement.position
                                rightPlacement.tile) :=
                            (hybridRaw_place_right window translation
                              leftCurrent.1 rightCurrent.1
                              rightPlacement.position rightPlacement.tile
                              hrightSide).symm
                          _ = hybridRaw window translation
                              (leftCurrent.1.place placement.position
                                placement.tile)
                              (rightCurrent.1.place rightPlacement.position
                                rightPlacement.tile) :=
                            (hybridRaw_place_left_ignored window translation
                              leftCurrent.1
                              (rightCurrent.1.place rightPlacement.position
                                rightPlacement.tile)
                              placement.position placement.tile hleftSide).symm
                          _ = hybridRaw window translation
                              (S.attachState leftCurrent placement.position
                                placement.tile leftEnabled).1
                              (S.attachState rightCurrent rightPlacement.position
                                rightPlacement.tile rightEnabled).1 := by
                            rw [S.attachState_val, S.attachState_val]
                      rcases leftIH leftOriginal rightTail hglobal
                          hremainingTails hseedMatchLeft htransferRight
                          hseedLeftNext hseedRightNext hhybridNext with
                        ⟨finish, hnextFinish, hfinish⟩
                      have hstep : S.OneStep hybrid next :=
                        S.canAttach_oneStep hybrid _ _ hattach
                      exact ⟨finish,
                        (Relation.ReflTransGen.single hstep).trans hnextFinish,
                        hfinish⟩

end Scheduler

end Movies

end Tile


