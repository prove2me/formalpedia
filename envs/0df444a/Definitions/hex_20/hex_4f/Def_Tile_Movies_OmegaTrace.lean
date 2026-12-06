-- Prove2me | Definitions.hex_20.hex_4f.Def_Tile_Movies_OmegaTrace
-- name    : Tile_Movies_OmegaTrace
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:23:03.7195+00:00
-- url     : https://prove2.me/theorems/204fce20-65e0-4867-952b-97777a5f0e88
-- title:
--   Tile.Movies.OmegaTrace
-- statement:
--   Window movies of omega assembly sequences.
--
--   Definition layer of module `Tile.Movies.OmegaTrace` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Movies/OmegaTrace.lean

import Mathlib.Data.List.Infix
import Definitions.hex_77.hex_db.Def_Tile_ATAM_Transitivity
import Definitions.hex_08.hex_21.Def_Tile_Movies_Trace

namespace Tile

namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- The placement selected from the genuine one-step transition at stage
`n`.  Classical choice selects event data, not a new legal transition. -/
def omegaPlacementAt (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) (n : ℕ) : S.Placement :=
  let event := (run.step n).event S
  ⟨event.position, event.tile⟩

/-- The selected omega placement is enabled in its advertised source state. -/
theorem omegaPlacementAt_canAttach (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial) (n : ℕ) :
    S.CanAttach (run.state n) (omegaPlacementAt S run n).position
      (omegaPlacementAt S run n).tile := by
  unfold omegaPlacementAt
  exact ((run.step n).event S).canAttach

/-- Attaching the selected placement reconstructs the next omega state
exactly. -/
theorem omegaPlacementAt_nextState (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial) (n : ℕ) :
    run.state (n + 1) =
      S.attachState (run.state n) (omegaPlacementAt S run n).position
        (omegaPlacementAt S run n).tile
        (omegaPlacementAt_canAttach S run n) := by
  unfold omegaPlacementAt
  exact ((run.step n).event S).after_eq

/-- Chronological placement data for the first `n` transitions of an omega
run. -/
def omegaPlacementPrefix (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) : ℕ → List S.Placement
  | 0 => []
  | n + 1 => omegaPlacementPrefix S run n ++ [omegaPlacementAt S run n]

/-- The zero-step omega placement prefix is empty. -/
@[simp]
theorem omegaPlacementPrefix_zero (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial) :
    omegaPlacementPrefix S run 0 = [] := rfl

/-- A successor placement prefix appends the exact next source event. -/
@[simp]
theorem omegaPlacementPrefix_succ (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial) (n : ℕ) :
    omegaPlacementPrefix S run (n + 1) =
      omegaPlacementPrefix S run n ++ [omegaPlacementAt S run n] := rfl

/-- The reconstructed placement prefix is a genuine finite run ending at the
corresponding omega stage. -/
theorem omegaPlacementPrefix_isRun (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial) (n : ℕ) :
    S.PlacementRun initial (omegaPlacementPrefix S run n) (run.state n) := by
  induction n with
  | zero =>
      simpa [run.start] using System.PlacementRun.nil initial
  | succ n ih =>
      exact ih.snoc S (omegaPlacementAt_canAttach S run n)
        (omegaPlacementAt_nextState S run n)

/-- Placement prefixes grow monotonically with the source stage. -/
theorem omegaPlacementPrefix_mono (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    {m n : ℕ} (h : m ≤ n) :
    omegaPlacementPrefix S run m <+: omegaPlacementPrefix S run n := by
  induction h with
  | refl => exact List.prefix_rfl
  | @step n h ih =>
      exact ih.trans (List.prefix_append
        (omegaPlacementPrefix S run n) [omegaPlacementAt S run n])

/-- The next `count` placements beginning at source stage `start`. -/
def omegaPlacementSegment (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) (start : ℕ) : ℕ → List S.Placement
  | 0 => []
  | count + 1 => omegaPlacementSegment S run start count ++
      [omegaPlacementAt S run (start + count)]

/-- A zero-length source segment contains no placements. -/
@[simp]
theorem omegaPlacementSegment_zero (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial) (start : ℕ) :
    omegaPlacementSegment S run start 0 = [] := rfl

/-- Extending a source segment appends the event at its new endpoint. -/
@[simp]
theorem omegaPlacementSegment_succ (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    (start count : ℕ) :
    omegaPlacementSegment S run start (count + 1) =
      omegaPlacementSegment S run start count ++
        [omegaPlacementAt S run (start + count)] := rfl

/-- Splitting an omega placement prefix at `start` gives its finite source
segment without changing chronological order. -/
theorem omegaPlacementPrefix_add (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    (start count : ℕ) :
    omegaPlacementPrefix S run (start + count) =
      omegaPlacementPrefix S run start ++
        omegaPlacementSegment S run start count := by
  induction count with
  | zero => simp
  | succ count ih =>
      rw [Nat.add_succ, omegaPlacementPrefix_succ,
        omegaPlacementSegment_succ, ih, List.append_assoc]

/-- Subtraction form of the placement split for two monotone source stages. -/
theorem omegaPlacementPrefix_eq_append_segment_of_le (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    {start stop : ℕ} (h : start ≤ stop) :
    omegaPlacementPrefix S run stop =
      omegaPlacementPrefix S run start ++
        omegaPlacementSegment S run start (stop - start) := by
  simpa [Nat.add_sub_of_le h] using
    omegaPlacementPrefix_add S run start (stop - start)

/-- Every extracted source segment is a genuine finite placement run between
its two advertised omega stages. -/
theorem omegaPlacementSegment_isRun (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    (start count : ℕ) :
    S.PlacementRun (run.state start) (omegaPlacementSegment S run start count)
      (run.state (start + count)) := by
  induction count with
  | zero => simpa using System.PlacementRun.nil (run.state start)
  | succ count ih =>
      rw [omegaPlacementSegment_succ, Nat.add_succ]
      exact ih.snoc S (omegaPlacementAt_canAttach S run (start + count))
        (omegaPlacementAt_nextState S run (start + count))

/-- Subtraction form of the segment run, convenient for monotone source
cursors. -/
theorem omegaPlacementSegment_to_isRun (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    {start stop : ℕ} (h : start ≤ stop) :
    S.PlacementRun (run.state start)
      (omegaPlacementSegment S run start (stop - start))
      (run.state stop) := by
  simpa [Nat.add_sub_of_le h] using
    omegaPlacementSegment_isRun S run start (stop - start)

/-- Observable batched movie emitted by the first `n` omega placements.
Empty placement batches remain omitted by `movieOf`. -/
def omegaMoviePrefix (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) (window : Geometry.Window d) (n : ℕ) :
    List (Batch d Label) :=
  movieOf (omegaPlacementPrefix S run n) window

/-- The zero-step observable omega movie is empty. -/
@[simp]
theorem omegaMoviePrefix_zero (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    (window : Geometry.Window d) :
    omegaMoviePrefix S run window 0 = [] := rfl

/-- One source step appends either its one atomic batch or nothing at all to
the compressed movie. -/
theorem omegaMoviePrefix_succ (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    (window : Geometry.Window d) (n : ℕ) :
    omegaMoviePrefix S run window (n + 1) =
      omegaMoviePrefix S run window n ++
        (nonemptyBatchOf window (omegaPlacementAt S run n).position
          (omegaPlacementAt S run n).tile).toList := by
  unfold omegaMoviePrefix movieOf
  rw [omegaPlacementPrefix_succ, List.filterMap_append]
  cases hbatch : nonemptyBatchOf window
      (omegaPlacementAt S run n).position
      (omegaPlacementAt S run n).tile <;> simp [hbatch]

/-- Observable movie prefixes are monotone even when intervening placements
produce empty batches. -/
theorem omegaMoviePrefix_mono (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    (window : Geometry.Window d) {m n : ℕ} (h : m ≤ n) :
    omegaMoviePrefix S run window m <+:
      omegaMoviePrefix S run window n := by
  exact (omegaPlacementPrefix_mono S run h).filterMap _

/-- Movie emission respects the same prefix/segment split as the underlying
placement history. -/
theorem omegaMoviePrefix_add (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    (window : Geometry.Window d) (start count : ℕ) :
    omegaMoviePrefix S run window (start + count) =
      omegaMoviePrefix S run window start ++
        movieOf (omegaPlacementSegment S run start count) window := by
  unfold omegaMoviePrefix movieOf
  rw [omegaPlacementPrefix_add, List.filterMap_append]

/-- Subtraction form of the movie split for two monotone source stages. -/
theorem omegaMoviePrefix_eq_append_segment_of_le (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    (window : Geometry.Window d) {start stop : ℕ} (h : start ≤ stop) :
    omegaMoviePrefix S run window stop =
      omegaMoviePrefix S run window start ++
        movieOf (omegaPlacementSegment S run start (stop - start)) window := by
  simpa [Nat.add_sub_of_le h] using
    omegaMoviePrefix_add S run window start (stop - start)

/-- A finite list is an observable prefix of an omega movie when some concrete
finite source stage has already emitted it. -/
def IsOmegaMoviePrefix (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) (window : Geometry.Window d)
    (candidate : List (Batch d Label)) : Prop :=
  ∃ n, candidate <+: omegaMoviePrefix S run window n

/-- Because one placement emits at most one atomic batch, every finite list prefix
of the compressed omega movie is the exact movie of some source stage.
This rules out stopping in the middle of a simultaneous batch. -/
theorem exists_stage_eq_of_isOmegaMoviePrefix (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    (window : Geometry.Window d) {candidate : List (Batch d Label)}
    (hcandidate : IsOmegaMoviePrefix S run window candidate) :
    ∃ n, omegaMoviePrefix S run window n = candidate := by
  rcases hcandidate with ⟨n, hn⟩
  induction n with
  | zero =>
      have hempty : candidate = [] := List.prefix_nil.mp hn
      exact ⟨0, hempty.symm⟩
  | succ n ih =>
      rw [omegaMoviePrefix_succ] at hn
      cases hbatch : nonemptyBatchOf window
          (omegaPlacementAt S run n).position
          (omegaPlacementAt S run n).tile with
      | none =>
          rw [hbatch] at hn
          simp only [Option.toList_none, List.append_nil] at hn
          exact ih hn
      | some batch =>
          rw [hbatch] at hn
          simp only [Option.toList_some] at hn
          by_cases hlength : candidate.length ≤
              (omegaMoviePrefix S run window n).length
          · exact ih ((List.isPrefix_append_of_length hlength).mp hn)
          · have hequalLength : candidate.length =
                (omegaMoviePrefix S run window n ++ [batch]).length := by
              have hupper := hn.length_le
              simp only [List.length_append, List.length_singleton] at hupper ⊢
              omega
            refine ⟨n + 1, ?_⟩
            rw [omegaMoviePrefix_succ, hbatch]
            exact (hn.eq_of_length hequalLength).symm

/-- If the current stage movie is already a prefix of a requested movie prefix
, the requested prefix is reached exactly at some no-earlier stage.
This is the finite intervening-segment search used by the omega scheduler. -/
theorem exists_stage_ge_eq_of_isOmegaMoviePrefix (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    (window : Geometry.Window d) (current : ℕ)
    {candidate : List (Batch d Label)}
    (hcurrent : omegaMoviePrefix S run window current <+: candidate)
    (hcandidate : IsOmegaMoviePrefix S run window candidate) :
    ∃ later, current ≤ later ∧
      omegaMoviePrefix S run window later = candidate := by
  rcases exists_stage_eq_of_isOmegaMoviePrefix S run window hcandidate with
    ⟨witness, hwitness⟩
  rcases le_total current witness with hle | hle
  · exact ⟨witness, hle, hwitness⟩
  · have hwitnessPrefix : candidate <+:
        omegaMoviePrefix S run window current := by
      rw [← hwitness]
      exact omegaMoviePrefix_mono S run window hle
    have hlength : candidate.length =
        (omegaMoviePrefix S run window current).length :=
      Nat.le_antisymm hwitnessPrefix.length_le hcurrent.length_le
    exact ⟨current, Nat.le_refl _,
      (hwitnessPrefix.eq_of_length hlength).symm⟩

/-- Every exact stage movie is an omega-movie prefix. -/
theorem omegaMoviePrefix_isPrefix (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    (window : Geometry.Window d) (n : ℕ) :
    IsOmegaMoviePrefix S run window (omegaMoviePrefix S run window n) :=
  ⟨n, List.prefix_rfl⟩

/-- Two compressed omega movies agree under `translation` when translating
every finite prefix of the left movie gives exactly a finite prefix of the
right movie, and conversely.  With this orientation, the finite analogue is
`left = translate (-translation) right`. -/
def OmegaMoviesAgreeUpToTranslation (S : System d Label)
    {leftInitial rightInitial : S.State}
    (left : S.OmegaSequence leftInitial)
    (right : S.OmegaSequence rightInitial)
    (leftWindow rightWindow : Geometry.Window d)
    (translation : Geometry.Position d) : Prop :=
  ∀ candidate,
    IsOmegaMoviePrefix S left leftWindow candidate ↔
      IsOmegaMoviePrefix S right rightWindow
        (translate translation candidate)

/-- Agreement is symmetric after reversing the translation vector. -/
theorem OmegaMoviesAgreeUpToTranslation.symm
    (S : System d Label) {leftInitial rightInitial : S.State}
    {left : S.OmegaSequence leftInitial}
    {right : S.OmegaSequence rightInitial}
    {leftWindow rightWindow : Geometry.Window d}
    {translation : Geometry.Position d}
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      rightWindow translation) :
    OmegaMoviesAgreeUpToTranslation S right left rightWindow leftWindow
      (-translation) := by
  intro candidate
  have hforward := hagrees (translate (-translation) candidate)
  simpa using hforward.symm

namespace OmegaSynchronization

/-- A pair of concrete source stages whose compressed movies agree exactly.
The right movie is stored in its natural translated frame. -/
structure Stage (S : System d Label)
    (left right : S.OmegaSequence S.seedState)
    (leftWindow rightWindow : Geometry.Window d)
    (translation : Geometry.Position d) where
  leftIndex : ℕ
  rightIndex : ℕ
  movies_eq : omegaMoviePrefix S right rightWindow rightIndex =
    translate translation (omegaMoviePrefix S left leftWindow leftIndex)

variable (S : System d Label)
  (left right : S.OmegaSequence S.seedState)
  (leftWindow rightWindow : Geometry.Window d)
  (translation : Geometry.Position d)

/-- Both empty placement prefixes form the initial synchronized stage. -/
def Stage.initial : Stage S left right leftWindow rightWindow translation where
  leftIndex := 0
  rightIndex := 0
  movies_eq := by simp [translate]

/-- Advancing the left source by one step has an exact matching right stage no
earlier than the current right cursor. -/
theorem Stage.exists_rightMatch
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      rightWindow translation)
    (stage : Stage S left right leftWindow rightWindow translation) :
    ∃ later, stage.rightIndex ≤ later ∧
      omegaMoviePrefix S right rightWindow later =
        translate translation
          (omegaMoviePrefix S left leftWindow (stage.leftIndex + 1)) := by
  apply exists_stage_ge_eq_of_isOmegaMoviePrefix S right rightWindow
    stage.rightIndex
  · rw [stage.movies_eq]
    simpa [translate] using
      (omegaMoviePrefix_mono S left leftWindow
        (Nat.le_succ stage.leftIndex)).map (Batch.translate translation)
  · exact (hagrees
      (omegaMoviePrefix S left leftWindow (stage.leftIndex + 1))).mp
      (omegaMoviePrefix_isPrefix S left leftWindow (stage.leftIndex + 1))

/-- Deterministically choose the first scheduler witness only at the level of
proof-irrelevant existence; no fairness oracle is introduced. -/
noncomputable def Stage.nextRightIndex
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      rightWindow translation)
    (stage : Stage S left right leftWindow rightWindow translation) : ℕ :=
  Classical.choose (stage.exists_rightMatch S left right leftWindow
    rightWindow translation hagrees)

/-- The chosen right match is no earlier than the old cursor and has exactly
the translated movie required by the newly advanced left cursor. -/
theorem Stage.nextRightIndex_spec
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      rightWindow translation)
    (stage : Stage S left right leftWindow rightWindow translation) :
    stage.rightIndex ≤ stage.nextRightIndex S left right leftWindow
        rightWindow translation hagrees ∧
      omegaMoviePrefix S right rightWindow
          (stage.nextRightIndex S left right leftWindow rightWindow
            translation hagrees) =
        translate translation
          (omegaMoviePrefix S left leftWindow (stage.leftIndex + 1)) :=
  Classical.choose_spec (stage.exists_rightMatch S left right leftWindow
    rightWindow translation hagrees)

/-- One synchronized half-round forces one new left placement and scans only
a finite intervening segment of the right source. -/
noncomputable def Stage.advanceLeft
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      rightWindow translation)
    (stage : Stage S left right leftWindow rightWindow translation) :
    Stage S left right leftWindow rightWindow translation where
  leftIndex := stage.leftIndex + 1
  rightIndex := stage.nextRightIndex S left right leftWindow rightWindow
    translation hagrees
  movies_eq := (stage.nextRightIndex_spec S left right leftWindow rightWindow
    translation hagrees).2

/-- The left half-round advances the left source by exactly one placement. -/
@[simp]
theorem Stage.advanceLeft_leftIndex
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      rightWindow translation)
    (stage : Stage S left right leftWindow rightWindow translation) :
    (stage.advanceLeft S left right leftWindow rightWindow translation
      hagrees).leftIndex = stage.leftIndex + 1 := rfl

/-- Matching a new left event never moves the right cursor backwards. -/
theorem Stage.rightIndex_le_advanceLeft
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      rightWindow translation)
    (stage : Stage S left right leftWindow rightWindow translation) :
    stage.rightIndex ≤
      (stage.advanceLeft S left right leftWindow rightWindow translation
        hagrees).rightIndex :=
  (stage.nextRightIndex_spec S left right leftWindow rightWindow translation
    hagrees).1

/-- Advancing the right source by one step has an exact inverse-translated
left match no earlier than the current left cursor. -/
theorem Stage.exists_leftMatch
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      rightWindow translation)
    (stage : Stage S left right leftWindow rightWindow translation) :
    ∃ later, stage.leftIndex ≤ later ∧
      omegaMoviePrefix S left leftWindow later =
        translate (-translation)
          (omegaMoviePrefix S right rightWindow (stage.rightIndex + 1)) := by
  apply exists_stage_ge_eq_of_isOmegaMoviePrefix S left leftWindow
    stage.leftIndex
  · have hmono := (omegaMoviePrefix_mono S right rightWindow
        (Nat.le_succ stage.rightIndex)).map (Batch.translate (-translation))
    have hcurrent : translate (-translation)
        (omegaMoviePrefix S right rightWindow stage.rightIndex) =
          omegaMoviePrefix S left leftWindow stage.leftIndex := by
      rw [stage.movies_eq]
      exact translate_neg translation _
    rw [← hcurrent]
    simpa [translate] using hmono
  · exact ((hagrees.symm S)
      (omegaMoviePrefix S right rightWindow (stage.rightIndex + 1))).mp
      (omegaMoviePrefix_isPrefix S right rightWindow (stage.rightIndex + 1))

/-- Choose a finite left scan witnessing the next exact right-movie prefix. -/
noncomputable def Stage.nextLeftIndex
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      rightWindow translation)
    (stage : Stage S left right leftWindow rightWindow translation) : ℕ :=
  Classical.choose (stage.exists_leftMatch S left right leftWindow
    rightWindow translation hagrees)

/-- The chosen left match is no earlier than the old cursor and has exactly
the inverse-translated movie required by the newly advanced right cursor. -/
theorem Stage.nextLeftIndex_spec
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      rightWindow translation)
    (stage : Stage S left right leftWindow rightWindow translation) :
    stage.leftIndex ≤ stage.nextLeftIndex S left right leftWindow rightWindow
        translation hagrees ∧
      omegaMoviePrefix S left leftWindow
          (stage.nextLeftIndex S left right leftWindow rightWindow translation
            hagrees) =
        translate (-translation)
          (omegaMoviePrefix S right rightWindow (stage.rightIndex + 1)) :=
  Classical.choose_spec (stage.exists_leftMatch S left right leftWindow
    rightWindow translation hagrees)

/-- The other half-round forces one new right placement and scans only a
finite intervening segment of the left source. -/
noncomputable def Stage.advanceRight
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      rightWindow translation)
    (stage : Stage S left right leftWindow rightWindow translation) :
    Stage S left right leftWindow rightWindow translation where
  leftIndex := stage.nextLeftIndex S left right leftWindow rightWindow
    translation hagrees
  rightIndex := stage.rightIndex + 1
  movies_eq := by
    rw [(stage.nextLeftIndex_spec S left right leftWindow rightWindow
      translation hagrees).2]
    simp

/-- Matching a new right event never moves the left cursor backwards. -/
theorem Stage.leftIndex_le_advanceRight
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      rightWindow translation)
    (stage : Stage S left right leftWindow rightWindow translation) :
    stage.leftIndex ≤
      (stage.advanceRight S left right leftWindow rightWindow translation
        hagrees).leftIndex :=
  (stage.nextLeftIndex_spec S left right leftWindow rightWindow translation
    hagrees).1

/-- The right half-round advances the right source by exactly one placement. -/
@[simp]
theorem Stage.advanceRight_rightIndex
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      rightWindow translation)
    (stage : Stage S left right leftWindow rightWindow translation) :
    (stage.advanceRight S left right leftWindow rightWindow translation
      hagrees).rightIndex = stage.rightIndex + 1 := rfl

/-- One full round forces progress in both source streams. -/
noncomputable def Stage.advanceBoth
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      rightWindow translation)
    (stage : Stage S left right leftWindow rightWindow translation) :
    Stage S left right leftWindow rightWindow translation :=
  (stage.advanceLeft S left right leftWindow rightWindow translation
    hagrees).advanceRight S left right leftWindow rightWindow translation
      hagrees

/-- Productive synchronized source stages.  Round `n + 1` consumes at least
one new placement from each source, while any matching scan remains finite. -/
noncomputable def stages
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      rightWindow translation) : ℕ →
    Stage S left right leftWindow rightWindow translation
  | 0 => Stage.initial S left right leftWindow rightWindow translation
  | n + 1 => (stages hagrees n).advanceBoth S left right leftWindow
      rightWindow translation hagrees

/-- The synchronized schedule begins at the two empty source prefixes. -/
@[simp]
theorem stages_zero
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      rightWindow translation) :
    stages S left right leftWindow rightWindow translation hagrees 0 =
      Stage.initial S left right leftWindow rightWindow translation := rfl

/-- A successor synchronized stage is one complete two-sided source round. -/
@[simp]
theorem stages_succ
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      rightWindow translation) (n : ℕ) :
    stages S left right leftWindow rightWindow translation hagrees (n + 1) =
      Stage.advanceBoth S left right leftWindow rightWindow translation hagrees
        (stages S left right leftWindow rightWindow translation hagrees n) := rfl

/-- Each completed round increases the left source index by at least one. -/
theorem stages_leftIndex_succ_lower
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      rightWindow translation) (n : ℕ) :
    (stages S left right leftWindow rightWindow translation hagrees n).leftIndex
        + 1 ≤
      (stages S left right leftWindow rightWindow translation hagrees
        (n + 1)).leftIndex := by
  rw [stages_succ]
  have h := Stage.leftIndex_le_advanceRight S left right leftWindow rightWindow
    translation hagrees
      (Stage.advanceLeft S left right leftWindow rightWindow translation hagrees
        (stages S left right leftWindow rightWindow translation hagrees n))
  simpa [Stage.advanceBoth] using h

/-- Each completed round increases the right source index by at least one. -/
theorem stages_rightIndex_succ_lower
    (hagrees : OmegaMoviesAgreeUpToTranslation S left right leftWindow
      rightWindow translation) (n : ℕ) :
    (stages S left right leftWindow rightWindow translation hagrees n).rightIndex
        + 1 ≤
      (stages S left right leftWindow rightWindow translation hagrees
        (n + 1)).rightIndex := by
  rw [stages_succ]
  have h := Nat.succ_le_succ
    (Stage.rightIndex_le_advanceLeft S left right leftWindow rightWindow
      translation hagrees
        (stages S left right leftWindow rightWindow translation hagrees n))
  simpa [Stage.advanceBoth] using h

end OmegaSynchronization

end

end Movies

end Tile


