-- Prove2me | Definitions.hex_6d.hex_15.Def_Tile_Movies_BondGeneral
-- name    : Tile_Movies_BondGeneral
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:48:59.439591+00:00
-- url     : https://prove2.me/theorems/6d154e89-c4e6-40be-b32b-af9eeb55ae38
-- title:
--   Tile.Movies.BondGeneral
-- statement:
--   Corollary 3.4 for finite and infinite assembly sequences.
--
--   Definition layer of module `Tile.Movies.BondGeneral` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Movies/BondGeneral.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_87.hex_cf.Def_Tile_Movies_SeededGeneral

namespace Tile

namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- The bond filter of one batch, written without the local `let`. -/
theorem bondedBatch_eq (glue : GluePhysics Label)
    (final : RawAssembly d (GluePort Label)) (batch : Batch d Label) :
    bondedBatch glue final batch =
      if (bondedEvents glue final batch).isEmpty then none
      else some ⟨batch.position, bondedEvents glue final batch⟩ := rfl

/-- A list-valued sequence that starts empty and grows by at most one entry
per step: the shape of the observed prefixes of a staged history. -/
structure StepFamily {α : Type*} (P : ℕ → List α) : Prop where
  zero : P 0 = []
  succ : ∀ n, ∃ next : Option α, P (n + 1) = P n ++ next.toList

namespace StepFamily

variable {α : Type*} {P : ℕ → List α}

theorem mono (hP : StepFamily P) {m n : ℕ} (h : m ≤ n) : P m <+: P n := by
  induction h with
  | refl => exact List.prefix_rfl
  | @step n _ ih =>
      obtain ⟨next, hnext⟩ := hP.succ n
      rw [hnext]
      exact ih.trans (List.prefix_append _ _)

/-- Every finite prefix of some stage is exactly some stage: a step adds at
most one entry, so no stage stops inside a step. -/
theorem exists_eq (hP : StepFamily P) {candidate : List α} {n : ℕ}
    (hn : candidate <+: P n) : ∃ m, P m = candidate := by
  induction n with
  | zero =>
      rw [hP.zero] at hn
      exact ⟨0, by rw [hP.zero]; exact (List.prefix_nil.mp hn).symm⟩
  | succ n ih =>
      obtain ⟨next, hnext⟩ := hP.succ n
      rw [hnext] at hn
      by_cases hlength : candidate.length ≤ (P n).length
      · exact ih ((List.isPrefix_append_of_length hlength).mp hn)
      · cases next with
        | none =>
            simp only [Option.toList_none, List.append_nil] at hn
            exact ih hn
        | some entry =>
            refine ⟨n + 1, ?_⟩
            rw [hnext]
            have hequal : candidate.length =
                (P n ++ (some entry).toList).length := by
              have hupper := hn.length_le
              simp only [Option.toList_some, List.length_append,
                List.length_singleton] at hupper ⊢
              omega
            exact (hn.eq_of_length hequal).symm

/-- A prefix that extends the current stage is reached at a later stage. -/
theorem exists_ge_eq (hP : StepFamily P) (current : ℕ)
    {candidate : List α} (hcurrent : P current <+: candidate)
    (hcandidate : ∃ n, candidate <+: P n) :
    ∃ later, current ≤ later ∧ P later = candidate := by
  obtain ⟨n, hn⟩ := hcandidate
  obtain ⟨witness, hwitness⟩ := hP.exists_eq hn
  rcases le_total current witness with hle | hle
  · exact ⟨witness, hle, hwitness⟩
  · have hback : candidate <+: P current := by
      rw [← hwitness]
      exact hP.mono hle
    have hlength : candidate.length = (P current).length :=
      Nat.le_antisymm hback.length_le hcurrent.length_le
    exact ⟨current, Nat.le_refl _, (hback.eq_of_length hlength).symm⟩

end StepFamily

/-- Two possibly infinite batched movies, observed through their finite
prefixes, agree after translating the left one by `v`. -/
def PrefixAgree (left right : ℕ → List (Batch d Label))
    (v : Geometry.Position d) : Prop :=
  ∀ candidate, (∃ n, candidate <+: left n) ↔
    (∃ n, translate v candidate <+: right n)

/-- A synchronized pair of stage indices. -/
def SyncPair (left right : ℕ → List (Batch d Label))
    (v : Geometry.Position d) : Type :=
  {p : ℕ × ℕ // right p.2 = translate v (left p.1)}

omit [DecidableEq Label] in
/-- From a synchronized pair, both histories advance by at least one stage to
a new synchronized pair.  Each search is finite because the target prefix is
already observed at some stage. -/
theorem exists_next_syncPair {left right : ℕ → List (Batch d Label)}
    {v : Geometry.Position d} (hleft : StepFamily left)
    (hright : StepFamily right) (hagree : PrefixAgree left right v)
    (p : SyncPair left right v) :
    ∃ q : SyncPair left right v,
      p.1.1 + 1 ≤ q.1.1 ∧ p.1.2 + 1 ≤ q.1.2 := by
  obtain ⟨⟨i, j⟩, hij⟩ := p
  obtain ⟨m, hjm, hm⟩ := hright.exists_ge_eq j
    (candidate := translate v (left (i + 1)))
    (by
      rw [hij]
      simpa [translate] using
        (hleft.mono (Nat.le_succ i)).map (Batch.translate v))
    ((hagree _).mp ⟨i + 1, List.prefix_rfl⟩)
  have hback : left (i + 1) = translate (-v) (right m) := by
    rw [hm, translate_neg]
  obtain ⟨k, hik, hk⟩ := hleft.exists_ge_eq (i + 1)
    (candidate := translate (-v) (right (m + 1)))
    (by
      rw [hback]
      simpa [translate] using
        (hright.mono (Nat.le_succ m)).map (Batch.translate (-v)))
    ((hagree _).mpr ⟨m + 1, by
      simpa only [translate_neg_left] using
        (List.prefix_rfl : right (m + 1) <+: right (m + 1))⟩)
  refine ⟨⟨(k, m + 1), ?_⟩, hik, Nat.succ_le_succ hjm⟩
  change right (m + 1) = translate v (left k)
  rw [hk, translate_neg_left]

/-- The productive synchronization schedule. -/
noncomputable def syncPairs {left right : ℕ → List (Batch d Label)}
    {v : Geometry.Position d} (hleft : StepFamily left)
    (hright : StepFamily right) (hagree : PrefixAgree left right v) :
    ℕ → SyncPair left right v
  | 0 => ⟨(0, 0), by
      change right 0 = translate v (left 0)
      rw [hleft.zero, hright.zero]
      rfl⟩
  | n + 1 => Classical.choose
      (exists_next_syncPair hleft hright hagree
        (syncPairs hleft hright hagree n))

/-- An assembly history from the anchored seed, presented by finite stages.
Stage `n` is a genuine finite placement run, and each stage appends at most
one placement to the previous one. -/
structure StagedHistory (S : System d Label) where
  placements : ℕ → List S.Placement
  state : ℕ → S.State
  run : ∀ n, S.PlacementRun S.seedState (placements n) (state n)
  placements_zero : placements 0 = []
  placements_succ : ∀ n, ∃ next : Option S.Placement,
    placements (n + 1) = placements n ++ next.toList

namespace StagedHistory

variable {S : System d Label} (history : StagedHistory S)

theorem placements_stepFamily : StepFamily history.placements :=
  ⟨history.placements_zero, history.placements_succ⟩

/-- The placements between two stages form a genuine run between them. -/
theorem exists_segment {m n : ℕ} (h : m ≤ n) :
    ∃ segment : List S.Placement,
      history.placements n = history.placements m ++ segment ∧
        S.PlacementRun (history.state m) segment (history.state n) := by
  obtain ⟨segment, hsegment⟩ := history.placements_stepFamily.mono h
  have hrun := history.run n
  rw [← hsegment] at hrun
  obtain ⟨middle, hfirst, hsecond⟩ :=
    System.PlacementRun.splitAppend S _ _ hrun
  have hmiddle : middle = history.state m :=
    System.PlacementRun.final_unique S hfirst (history.run m)
  subst hmiddle
  exact ⟨segment, hsegment.symm, hsecond⟩

theorem state_mono {m n : ℕ} (h : m ≤ n) :
    Configuration.IsSubconfiguration (history.state m).1
      (history.state n).1 := by
  obtain ⟨_, _, hrun⟩ := history.exists_segment h
  exact hrun.isSubconfiguration S

theorem state_zero : history.state 0 = S.seedState := by
  have hrun := history.run 0
  rw [history.placements_zero] at hrun
  exact (System.PlacementRun.final_unique S (System.PlacementRun.nil _)
    hrun).symm

/-- The stage results as an irreversible configuration chain. -/
def toOmegaChain : Configuration.OmegaChain (Geometry.Position d)
    (TileType d (GluePort Label)) where
  state n := (history.state n).1
  mono_succ n := history.state_mono (Nat.le_succ n)

/-- The result of the history: the pointwise union of its stages. -/
noncomputable def limitRaw : RawAssembly d (GluePort Label) :=
  history.toOmegaChain.limit

/-- The bond-forming submovie of the history, observed at stage `n`: the
movie of the first `n` stages filtered against the complete result. -/
noncomputable def bondPrefix (window : Geometry.Window d) (n : ℕ) :
    List (Batch d Label) :=
  bondTrace S.glue history.limitRaw (movieOf (history.placements n) window)

end StagedHistory

/-- The bond-forming submovies of two staged histories agree after the window
translation. -/
def BondPrefixesAgree {S : System d Label} (left right : StagedHistory S)
    (leftWindow rightWindow : Geometry.Window d)
    (translation : Geometry.Position d) : Prop :=
  PrefixAgree (left.bondPrefix leftWindow) (right.bondPrefix rightWindow)
    translation

/-- Legal hybrids along a schedule of stage pairs, each reached from the
previous one by a finite splice block. -/
noncomputable def scheduleCursor {S : System d Label}
    (left right : StagedHistory S)
    (window : Geometry.Window d) (translation : Geometry.Position d)
    (leftIndex rightIndex : ℕ → ℕ)
    (hzero : leftIndex 0 = 0 ∧ rightIndex 0 = 0)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆ (window.translate translation).shore false)
    (hstep : ∀ n {hybrid : S.State},
      hybrid.1 = hybridRaw window translation (left.state (leftIndex n)).1
        (right.state (rightIndex n)).1 →
      ∃ finish : S.State, S.FiniteProduces hybrid finish ∧
        finish.1 = hybridRaw window translation
          (left.state (leftIndex (n + 1))).1
          (right.state (rightIndex (n + 1))).1) :
    (n : ℕ) → {hybrid : S.State // hybrid.1 = hybridRaw window translation
      (left.state (leftIndex n)).1 (right.state (rightIndex n)).1}
  | 0 => ⟨S.seedState, by
      rw [hzero.1, hzero.2, left.state_zero, right.state_zero]
      change S.seed = hybridRaw window translation S.seed S.seed
      exact (hybridRaw_seed window translation S.seed hseedLeft
        hseedRight).symm⟩
  | n + 1 =>
      let cursor := scheduleCursor left right window translation leftIndex
        rightIndex hzero hseedLeft hseedRight hstep n
      ⟨Classical.choose (hstep n cursor.2),
        (Classical.choose_spec (hstep n cursor.2)).2⟩

/-- An omega run, staged by its placement prefixes. -/
def StagedHistory.ofOmega {S : System d Label}
    (run : S.OmegaSequence S.seedState) : StagedHistory S where
  placements := omegaPlacementPrefix S run
  state := run.state
  run := omegaPlacementPrefix_isRun S run
  placements_zero := rfl
  placements_succ n := ⟨some (omegaPlacementAt S run n), rfl⟩

@[simp]
theorem StagedHistory.ofOmega_limitRaw {S : System d Label}
    (run : S.OmegaSequence S.seedState) :
    (StagedHistory.ofOmega run).limitRaw = run.limitRaw S := rfl

theorem exists_state_take {S : System d Label} {final : S.State}
    {placements : List S.Placement}
    (run : S.PlacementRun S.seedState placements final) (n : ℕ) :
    ∃ middle : S.State,
      S.PlacementRun S.seedState (placements.take n) middle := by
  by_cases hn : n ≤ placements.length
  · obtain ⟨middle, hmiddle, _⟩ := System.PlacementRun.splitAt S run n hn
    exact ⟨middle, hmiddle⟩
  · rw [List.take_of_length_le (by omega)]
    exact ⟨final, run⟩

/-- A finite run, staged by its prefixes; it stutters after its last
placement. -/
noncomputable def StagedHistory.ofFinite {S : System d Label} {final : S.State}
    {placements : List S.Placement}
    (run : S.PlacementRun S.seedState placements final) : StagedHistory S where
  placements n := placements.take n
  state n := Classical.choose (exists_state_take run n)
  run n := Classical.choose_spec (exists_state_take run n)
  placements_zero := List.take_zero
  placements_succ n := ⟨placements[n]?, List.take_add_one⟩

/-- Stage view of a finite-or-omega source history. -/
noncomputable def SeededSource.staged {S : System d Label} :
    SeededSource S → StagedHistory S
  | .finite _ _ run => StagedHistory.ofFinite run
  | .omega run => StagedHistory.ofOmega run

/-- **Bond-forming submovie agreement for finite-or-omega histories.**  The
bond-forming submovies `B(M_{α,w})` and `B(M_{β,w+c})` (each filtered
against its own complete result) have the same finite prefixes after
translating the first by `c`.  For two finite histories this is ordinary
equality (`bondMoviesAgree_of_finite`). -/
def BondMoviesAgreeUpToTranslation (S : System d Label)
    (left right : SeededSource S) (window : Geometry.Window d)
    (translation : Geometry.Position d) : Prop :=
  BondPrefixesAgree left.staged right.staged window
    (window.translate translation) translation

end

end Movies

end Tile


