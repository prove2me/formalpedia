-- Prove2me | Definitions.hex_c3.hex_09.Def_Tile_ATAM_FiniteBlockChain
-- name    : Tile_ATAM_FiniteBlockChain
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:16:34.433063+00:00
-- url     : https://prove2.me/theorems/c3094908-fdee-413c-8383-76dd88962e3a
-- title:
--   Tile.ATAM.FiniteBlockChain
-- statement:
--   Compressing finite production blocks.
--
--   Definition layer of module `Tile.ATAM.FiniteBlockChain` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/ATAM/FiniteBlockChain.lean

import Mathlib.Data.List.Infix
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
import Definitions.hex_75.hex_72.Def_Tile_ATAM_Replay_part2

namespace Tile

namespace ATAM

namespace System

noncomputable section

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

theorem placementRun_append (S : System d Label)
    {first middle last : S.State} {left right : List S.Placement}
    (hleft : S.PlacementRun first left middle)
    (hright : S.PlacementRun middle right last) :
    S.PlacementRun first (left ++ right) last := by
  induction hleft with
  | nil => simpa using hright
  | @cons before finish placement rest enabled tail ih =>
      simp only [List.cons_append]
      exact PlacementRun.cons enabled (ih hright)

theorem placementRun_splitAt (S : System d Label)
    {first last : S.State} {placements : List S.Placement}
    (run : S.PlacementRun first placements last) (count : ℕ) :
    ∃ middle : S.State,
      S.PlacementRun first (placements.take count) middle ∧
        S.PlacementRun middle (placements.drop count) last := by
  induction run generalizing count with
  | @nil state =>
      refine ⟨state, ?_, ?_⟩
      · simpa using PlacementRun.nil _
      · simpa using PlacementRun.nil _
  | @cons before finish placement rest enabled tail ih =>
      cases count with
      | zero =>
          refine ⟨before, ?_, ?_⟩
          · simpa using PlacementRun.nil _
          · simpa using PlacementRun.cons enabled tail
      | succ count =>
          rcases ih count with ⟨middle, hleading, htrailing⟩
          exact ⟨middle, PlacementRun.cons enabled hleading, htrailing⟩

theorem placementRun_finish_unique (S : System d Label)
    {first leftFinish rightFinish : S.State}
    {placements : List S.Placement}
    (left : S.PlacementRun first placements leftFinish)
    (right : S.PlacementRun first placements rightFinish) :
    leftFinish = rightFinish := by
  induction left with
  | nil =>
      cases right
      rfl
  | @cons before leftFinish placement rest leftEnabled leftTail ih =>
      cases right with
      | @cons _ rightFinish _ _ rightEnabled rightTail =>
          have hnext :
              S.attachState before placement.position placement.tile leftEnabled =
                S.attachState before placement.position placement.tile rightEnabled := by
            apply Subtype.ext
            simp only [S.attachState_val]
          cases hnext
          exact ih rightTail

theorem placementRun_unsnoc (S : System d Label)
    {first finish : S.State} {leading : List S.Placement}
    {last : S.Placement}
    (run : S.PlacementRun first (leading ++ [last]) finish) :
    ∃ middle : S.State,
      ∃ enabled : S.CanAttach middle last.position last.tile,
        S.PlacementRun first leading middle ∧
          finish = S.attachState middle last.position last.tile enabled := by
  rcases placementRun_splitAt S run leading.length with
    ⟨middle, hleading, hlast⟩
  have htake : (leading ++ [last]).take leading.length = leading := by simp
  have hdrop : (leading ++ [last]).drop leading.length = [last] := by simp
  rw [htake] at hleading
  rw [hdrop] at hlast
  cases hlast with
  | @cons _ finish _ _ enabled tail =>
      cases tail
      exact ⟨middle, enabled, hleading, rfl⟩

/-- A sequence of finite production blocks beginning at `initial`.

The block relation is reflexive, so consecutive boundary states may coincide.
The later compression counts the genuine placements inside the blocks rather
than treating every block index as a physical assembly step. -/
structure FiniteBlockChain (S : System d Label) (initial : S.State) where
  boundary : ℕ → S.State
  boundary_zero : boundary 0 = initial
  block : ∀ n, S.FiniteProduces (boundary n) (boundary (n + 1))

namespace FiniteBlockChain

variable {S : System d Label} {initial : S.State}

/-- A fixed chronological placement list selected from the `n`th finite
production block.  Classical choice only exposes a history already guaranteed
by `FiniteProduces`; it does not select a new transition. -/
noncomputable def blockPlacements
    (chain : FiniteBlockChain S initial) (n : ℕ) : List S.Placement :=
  Classical.choose
    (PlacementRun.exists_of_finiteProduces S (chain.block n))

/-- The selected list for a block is an exact explicit placement run between
the advertised boundary states. -/
theorem blockPlacements_isRun
    (chain : FiniteBlockChain S initial) (n : ℕ) :
    S.PlacementRun (chain.boundary n) (chain.blockPlacements n)
      (chain.boundary (n + 1)) :=
  Classical.choose_spec
    (PlacementRun.exists_of_finiteProduces S (chain.block n))

/-- All genuine placements in the blocks strictly before boundary `n`, in
chronological order. -/
def placementsBefore (chain : FiniteBlockChain S initial) : ℕ → List S.Placement
  | 0 => []
  | n + 1 => chain.placementsBefore n ++ chain.blockPlacements n

/-- No placement occurs before the zeroth block boundary. -/
@[simp]
theorem placementsBefore_zero (chain : FiniteBlockChain S initial) :
    chain.placementsBefore 0 = [] := rfl

/-- Advancing one block appends precisely that block's selected placement
history to the preceding flattened history. -/
@[simp]
theorem placementsBefore_succ (chain : FiniteBlockChain S initial) (n : ℕ) :
    chain.placementsBefore (n + 1) =
      chain.placementsBefore n ++ chain.blockPlacements n := rfl

/-- Flattening the first `n` blocks gives one explicit finite placement run
from the initial state to the `n`th boundary. -/
theorem placementsBefore_isRun
    (chain : FiniteBlockChain S initial) (n : ℕ) :
    S.PlacementRun initial (chain.placementsBefore n) (chain.boundary n) := by
  induction n with
  | zero =>
      rw [chain.boundary_zero]
      exact PlacementRun.nil initial
  | succ n ih =>
      rw [placementsBefore_succ]
      exact placementRun_append S ih (chain.blockPlacements_isRun n)

/-- Flattened placement histories grow by list prefix as more blocks are
included. -/
theorem placementsBefore_mono (chain : FiniteBlockChain S initial)
    {m n : ℕ} (h : m ≤ n) :
    chain.placementsBefore m <+: chain.placementsBefore n := by
  induction h with
  | refl => exact List.prefix_rfl
  | @step n h ih =>
      exact ih.trans (List.prefix_append
        (chain.placementsBefore n) (chain.blockPlacements n))

/-- Cumulative number of genuine one-tile attachments before boundary `n`.
Empty finite blocks contribute zero. -/
def emittedCount (chain : FiniteBlockChain S initial) (n : ℕ) : ℕ :=
  (chain.placementsBefore n).length

/-- The boundary raw assemblies form an immutable configuration chain. -/
def toOmegaChain (chain : FiniteBlockChain S initial) :
    Configuration.OmegaChain (Geometry.Position d)
      (TileType d (GluePort Label)) where
  state n := (chain.boundary n).1
  mono_succ n := (chain.block n).isSubconfiguration S

/-- Pointwise union of all finite block-boundary assemblies. -/
noncomputable def limitRaw (chain : FiniteBlockChain S initial) :
    RawAssembly d (GluePort Label) :=
  chain.toOmegaChain.limit

/-- The chain contains unboundedly many genuine placements.  This condition
allows empty blocks but rules out eventual stabilization of the flattened
physical history. -/
def UnboundedPlacements (chain : FiniteBlockChain S initial) : Prop :=
  ∀ k, ∃ n, k ≤ chain.emittedCount n

/-- First block boundary whose flattened history contains at least `k`
genuine placements. -/
noncomputable def coverIndex (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) (k : ℕ) : ℕ :=
  Nat.find (hunbounded k)

/-- The selected covering boundary contains the requested placement prefix. -/
theorem le_emittedCount_coverIndex (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) (k : ℕ) :
    k ≤ chain.emittedCount (chain.coverIndex hunbounded k) :=
  Nat.find_spec (hunbounded k)

/-- Canonical first `k` placements of an unbounded flattened block history. -/
noncomputable def compressedPlacements (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) (k : ℕ) : List S.Placement :=
  (chain.placementsBefore (chain.coverIndex hunbounded k)).take k

/-- Any sufficiently long block boundary has the same first `k` flattened
placements as the canonical compressed prefix. -/
theorem compressedPlacements_eq_take (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) {k n : ℕ}
    (hkn : k ≤ chain.emittedCount n) :
    chain.compressedPlacements hunbounded k =
      (chain.placementsBefore n).take k := by
  have hcover : chain.coverIndex hunbounded k ≤ n :=
    Nat.find_min' (hunbounded k) hkn
  have hprefix := chain.placementsBefore_mono hcover
  have htake := hprefix.take k
  have hcoverLength :
      k ≤ (chain.placementsBefore (chain.coverIndex hunbounded k)).length := by
    exact chain.le_emittedCount_coverIndex hunbounded k
  have hnLength : k ≤ (chain.placementsBefore n).length := hkn
  apply htake.eq_of_length
  simp only [List.length_take]
  rw [Nat.min_eq_left hcoverLength, Nat.min_eq_left hnLength]

/-- The canonical compressed prefix contains exactly `k` placements. -/
theorem compressedPlacements_length (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) (k : ℕ) :
    (chain.compressedPlacements hunbounded k).length = k := by
  unfold compressedPlacements
  rw [List.length_take, Nat.min_eq_left]
  exact chain.le_emittedCount_coverIndex hunbounded k

/-- The `(k+1)`st covering boundary supplies the next genuine flattened
placement. -/
noncomputable def compressedPlacement (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) (k : ℕ) : S.Placement :=
  let history := chain.placementsBefore (chain.coverIndex hunbounded (k + 1))
  history[k]'(by
    have h := chain.le_emittedCount_coverIndex hunbounded (k + 1)
    change k + 1 ≤ history.length at h
    exact Nat.lt_of_succ_le h)

/-- Successive canonical prefixes differ by exactly the next genuine
placement; no empty finite block becomes a stuttering omega transition. -/
theorem compressedPlacements_succ (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) (k : ℕ) :
    chain.compressedPlacements hunbounded (k + 1) =
      chain.compressedPlacements hunbounded k ++
        [chain.compressedPlacement hunbounded k] := by
  let history := chain.placementsBefore (chain.coverIndex hunbounded (k + 1))
  have hk : k < history.length := by
    have h := chain.le_emittedCount_coverIndex hunbounded (k + 1)
    change k + 1 ≤ history.length at h
    exact Nat.lt_of_succ_le h
  have hcurrent : chain.compressedPlacements hunbounded k = history.take k := by
    apply chain.compressedPlacements_eq_take hunbounded
    exact Nat.le_trans (Nat.le_succ k)
      (chain.le_emittedCount_coverIndex hunbounded (k + 1))
  have hnext : chain.compressedPlacements hunbounded (k + 1) =
      history.take (k + 1) := by
    exact chain.compressedPlacements_eq_take hunbounded
      (chain.le_emittedCount_coverIndex hunbounded (k + 1))
  rw [hnext, hcurrent]
  symm
  exact List.take_concat_get' history k hk

/-- State reached after the canonical first `k` flattened placements. -/
noncomputable def compressedState (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) (k : ℕ) : S.State :=
  Classical.choose (by
    let n := chain.coverIndex hunbounded k
    rcases placementRun_splitAt S (chain.placementsBefore_isRun n) k with
      ⟨middle, hleading, _htrailing⟩
    exact ⟨middle, hleading⟩ :
      ∃ middle, S.PlacementRun initial
        (chain.compressedPlacements hunbounded k) middle)

/-- The compressed state is reached by exactly its canonical placement prefix
. -/
theorem compressedState_isRun (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) (k : ℕ) :
    S.PlacementRun initial (chain.compressedPlacements hunbounded k)
      (chain.compressedState hunbounded k) :=
  Classical.choose_spec (by
    let n := chain.coverIndex hunbounded k
    rcases placementRun_splitAt S (chain.placementsBefore_isRun n) k with
      ⟨middle, hleading, _htrailing⟩
    exact ⟨middle, hleading⟩ :
      ∃ middle, S.PlacementRun initial
        (chain.compressedPlacements hunbounded k) middle)

/-- Consecutive compressed states are related by one genuine aTAM
attachment. -/
theorem compressedState_step (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) (k : ℕ) :
    S.OneStep (chain.compressedState hunbounded k)
      (chain.compressedState hunbounded (k + 1)) := by
  have hrun : S.PlacementRun initial
      (chain.compressedPlacements hunbounded k ++
        [chain.compressedPlacement hunbounded k])
      (chain.compressedState hunbounded (k + 1)) := by
    rw [← chain.compressedPlacements_succ hunbounded k]
    exact chain.compressedState_isRun hunbounded (k + 1)
  rcases placementRun_unsnoc S hrun with
    ⟨middle, enabled, hleading, hfinish⟩
  have hmiddle : middle = chain.compressedState hunbounded k :=
    placementRun_finish_unique S hleading
      (chain.compressedState_isRun hunbounded k)
  subst middle
  rw [hfinish]
  exact S.canAttach_oneStep _ _ _ enabled

/-- Strict omega sequence obtained by deleting all empty finite blocks and
retaining every genuine flattened placement. -/
noncomputable def compressedRun (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) : S.OmegaSequence initial where
  state := chain.compressedState hunbounded
  start := by
    have hempty : chain.compressedPlacements hunbounded 0 = [] :=
      List.length_eq_zero_iff.mp
        (chain.compressedPlacements_length hunbounded 0)
    apply placementRun_finish_unique S
      (chain.compressedState_isRun hunbounded 0)
    simpa [hempty] using PlacementRun.nil initial
  step := chain.compressedState_step hunbounded

end FiniteBlockChain

end

end System

end ATAM

end Tile


