-- Prove2me | Definitions.hex_01.hex_57.Def_Tile_ATAM_OmegaReplay
-- name    : Tile_ATAM_OmegaReplay
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:50:28.95407+00:00
-- url     : https://prove2.me/theorems/01577997-3e0b-46f0-8f36-b3d02f8b7d03
-- title:
--   Tile.ATAM.OmegaReplay
-- statement:
--   Replaying finite-or-omega histories above an intermediate state.
--
--   Definition layer of module `Tile.ATAM.OmegaReplay` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/OmegaReplay.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_38.hex_ce.Def_Tile_ATAM_Replay_part3
import Definitions.hex_24.hex_7b.Def_Tile_ATAM_Terminal
import Definitions.hex_a3.hex_83.Def_Tile_ATAM_FiniteBlockChain_part2
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation

namespace Tile

namespace ATAM

namespace System

noncomputable section

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace OmegaReplay

variable (S : System d Label) {sourceStart ambient : S.State}
  (run : S.OmegaSequence sourceStart)

/-- At source index `n`, a replay cursor is any legal state lying between the
whole `n`th source stage and the fixed source omega result.  The initial cursor
is `ambient`; subsequent finite-production blocks preserve its tiles by
monotonicity rather than by an additional field of this structure. -/
structure Cursor (n : ℕ) where
  /-- The legal intermediate assembly associated with source index `n`. -/
  state : S.State
  /-- Source stage `n` is contained in the intermediate assembly. -/
  source_le : Configuration.IsSubconfiguration (run.state n).1 state.1
  /-- The intermediate assembly remains below the fixed source omega limit. -/
  state_le_limit :
    Configuration.IsSubconfiguration state.1 (run.limitState S).1

/-- The initial cursor is the supplied intermediate state. -/
def Cursor.initial
    (hstartAmbient :
      Configuration.IsSubconfiguration sourceStart.1 ambient.1)
    (hambientLimit :
      Configuration.IsSubconfiguration ambient.1 (run.limitState S).1) :
    Cursor S run 0 where
  state := ambient
  source_le := by simpa only [run.start] using hstartAmbient
  state_le_limit := hambientLimit

/-- Advancing one source index returns a finite replay block to some cursor
that contains source stage `n + 1` and remains below the fixed source omega
result.  The interface does not prescribe which admissible merge witness is
chosen or characterize when that block is reflexive. -/
structure Successor {n : ℕ} (current : Cursor S run n) where
  /-- A cursor containing source stage `n + 1` and lying below the source limit. -/
  next : Cursor S run (n + 1)
  /-- A finite legal production from the current cursor to the next cursor. -/
  block : S.FiniteProduces current.state next.state

/-- A legal merge successor exists for every cursor.  The result is stated as
`Nonempty` so the proof may eliminate the propositional existence returned by
`replayInside`; `advance` below then makes one classical but fixed choice. -/
theorem successor_nonempty {n : ℕ} (current : Cursor S run n) :
    Nonempty (Successor S run current) := by
  have hsource : S.FiniteProduces (run.state n) (run.state (n + 1)) :=
    Relation.ReflTransGen.single (run.step n)
  have hnextLimit : Configuration.IsSubconfiguration
      (run.state (n + 1)).1 (run.limitState S).1 :=
    run.stage_le_limitRaw S (n + 1)
  rcases hsource.replayInside S hnextLimit current.source_le
      current.state_le_limit with
    ⟨merged, hblock, hnextMerged, hmergedLimit⟩
  exact ⟨
    { next :=
        { state := merged
          source_le := hnextMerged
          state_le_limit := hmergedLimit }
      block := hblock }⟩

/-- Choose one finite cursor advance supplied by `successor_nonempty`.  Its
certified content is only the next-stage inclusion and the upper limit bound. -/
def advance {n : ℕ} (current : Cursor S run n) :
    Successor S run current :=
  Classical.choice (successor_nonempty S run current)

variable
  (hstartAmbient : Configuration.IsSubconfiguration sourceStart.1 ambient.1)
  (hambientLimit :
    Configuration.IsSubconfiguration ambient.1 (run.limitState S).1)

/-- Iterating `advance` gives a cursor at every source index. -/
def cursor : (n : ℕ) → Cursor S run n
  | 0 => Cursor.initial S run hstartAmbient hambientLimit
  | n + 1 => (advance S run (cursor n)).next

/-- The replay cursor at index zero is definitionally the supplied ambient
state, equipped with the two interval inclusions used by the construction. -/
@[simp]
theorem cursor_zero :
    cursor S run hstartAmbient hambientLimit 0 =
      Cursor.initial S run hstartAmbient hambientLimit := rfl

/-- A successor cursor is the globally fixed merge chosen by `advance` from
the preceding cursor; this equation unfolds the recursive cursor sequence. -/
@[simp]
theorem cursor_succ (n : ℕ) :
    cursor S run hstartAmbient hambientLimit (n + 1) =
      (advance S run (cursor S run hstartAmbient hambientLimit n)).next := rfl

/-- The cursor sequence as finite production blocks, rooted at `ambient`. -/
def finiteBlockChain : S.FiniteBlockChain ambient where
  boundary n := (cursor S run hstartAmbient hambientLimit n).state
  boundary_zero := rfl
  block n := by
    rw [cursor_succ]
    exact (advance S run
      (cursor S run hstartAmbient hambientLimit n)).block

/-- The replay block chain has exactly the source omega union.  One inclusion
uses that every cursor stays below the source result; the other uses that the
`n`th cursor already contains the `n`th source stage. -/
theorem finiteBlockChain_limitRaw :
    (finiteBlockChain S run hstartAmbient hambientLimit).limitRaw =
      run.limitRaw S := by
  apply Configuration.IsSubconfiguration.antisymm
  · apply (finiteBlockChain S run hstartAmbient hambientLimit).toOmegaChain.limit_least
    intro n
    exact (cursor S run hstartAmbient hambientLimit n).state_le_limit
  · apply (run.toOmegaChain S).limit_least
    intro n
    exact (cursor S run hstartAmbient hambientLimit n).source_le.trans
      ((finiteBlockChain S run hstartAmbient hambientLimit).toOmegaChain.stage_le_limit n)

/-- Every legal intermediate state between an omega source start and its
result produces that same result.  Empty merge blocks are removed by
`FiniteBlockChain`, yielding either a finite history or a strict omega one. -/
theorem produces_limitState
    (hstartAmbient :
      Configuration.IsSubconfiguration sourceStart.1 ambient.1)
    (hambientLimit :
      Configuration.IsSubconfiguration ambient.1 (run.limitState S).1) :
    S.Produces ambient (run.limitState S) := by
  rcases (finiteBlockChain S run hstartAmbient hambientLimit).exists_produces_limit
      with ⟨finish, hproduce, hfinishRaw⟩
  have hfinish : finish = run.limitState S := by
    apply Subtype.ext
    exact hfinishRaw.trans
      (finiteBlockChain_limitRaw S run hstartAmbient hambientLimit)
  simpa only [hfinish] using hproduce

end OmegaReplay

/-- Collision-free subassembly replay for the full paper-facing production
relation.  If `ambient` is a legal state between the endpoints of a finite or
omega source production, every source tile missing from `ambient` can be
replayed, and the exact source result remains producible from `ambient`. -/
theorem Produces.replayFromIntermediate (S : System d Label)
    {sourceStart sourceFinish ambient : S.State}
    (hsource : S.Produces sourceStart sourceFinish)
    (hstartAmbient :
      Configuration.IsSubconfiguration sourceStart.1 ambient.1)
    (hambientFinish :
      Configuration.IsSubconfiguration ambient.1 sourceFinish.1) :
    S.Produces ambient sourceFinish := by
  rcases hsource with hfinite | homega
  · exact (hfinite.replayFromIntermediate S hstartAmbient hambientFinish).toProduces S
  · rcases homega with ⟨run, hresult⟩
    subst sourceFinish
    exact OmegaReplay.produces_limitState S run hstartAmbient hambientFinish

/-- On original-system producible states, broad reachability is exactly tilewise
containment. Replay the finish's original history above the proposed start;
this includes omega finishes and imposes no temperature-one assumption. -/
theorem produces_iff_isSubconfiguration_of_producible (S : System d Label)
    {source finish : S.State} (hsource : S.Producible source)
    (hfinish : S.Producible finish) :
    S.Produces source finish ↔ Configuration.IsSubconfiguration source.1 finish.1 := by
  constructor
  · exact Produces.isSubconfiguration S
  · intro hsub
    exact hfinish.replayFromIntermediate S (Produces.isSubconfiguration S hsource) hsub

end

end System

end ATAM

end Tile


