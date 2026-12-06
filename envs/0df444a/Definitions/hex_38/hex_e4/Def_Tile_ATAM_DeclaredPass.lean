-- Prove2me | Definitions.hex_38.hex_e4.Def_Tile_ATAM_DeclaredPass
-- name    : Tile_ATAM_DeclaredPass
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:30:08.019356+00:00
-- url     : https://prove2.me/theorems/38e40910-d3cd-437b-8729-557abff40aed
-- title:
--   Tile.ATAM.DeclaredPass
-- statement:
--   Declared passes: cut, phase contract, effect and declared exit.
--
--   Definition layer of module `Tile.ATAM.DeclaredPass` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/DeclaredPass.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_97.hex_a9.Def_Tile_ATAM_ResidueLedger
import Definitions.hex_24.hex_7b.Def_Tile_ATAM_Terminal
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation

set_option autoImplicit false

namespace Tile

namespace ATAM

open Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- **A local frontier claim**: inside `scope`, the attachable moves are exactly
`moves`.  A global `EnabledFrontier` is the case `scope = univ`
(`LocalFrontier.global_holds_iff`); a regional claim stays true while unrelated
jobs grow elsewhere. -/
structure LocalFrontier (S : System d Label) where
  /-- The cells the claim speaks about. -/
  scope : Set (Position d)
  /-- The attachable moves inside the scope. -/
  moves : Finset (Position d × TileType d (GluePort Label))

namespace LocalFrontier

variable {S : System d Label}

/-- The claim holds at a state. -/
def Holds (F : LocalFrontier S) (st : S.State) : Prop :=
  ∀ p ∈ F.scope, ∀ t, S.CanAttach st p t ↔ (p, t) ∈ F.moves

end LocalFrontier

/-- **A cut**: a materialized positional requirement, a local frontier claim,
and a semantic extra (decoder facts, a regional rim invariant, ...). -/
structure Cut (S : System d Label) where
  /-- Cells required occupied / vacant. -/
  need : CutNeed d
  /-- The frontier claim. -/
  frontier : LocalFrontier S
  /-- Anything else the next consumer needs. -/
  extra : S.State → Prop

/-- A cut holds at a state. -/
def Cut.Holds {S : System d Label} (C : Cut S) (st : S.State) : Prop :=
  C.need.Holds st.1 ∧ C.frontier.Holds st ∧ C.extra st

/-- **A pass with a declared exit.**  `Phase` is the pass's own control state,
`Outcome` its semantic result.  Only active phases (`done q = none`) owe a
step classification; at a completed phase the next legal step belongs to the
next pass, which the composition layer starts with zero physical steps. -/
structure DeclaredPass (S : System d Label) where
  /-- Local control phases. -/
  Phase : Type
  /-- Semantic outcomes of a completed pass. -/
  Outcome : Type
  /-- The phase at the entry cut. -/
  start : Phase
  /-- The regional phase classifier. -/
  At : Phase → S.State → Prop
  /-- Completed phases and their outcomes. -/
  done : Phase → Option Outcome
  /-- The entry cut. -/
  entry : Cut S
  /-- The declared exit, per outcome. -/
  exit : Outcome → Cut S
  /-- Every cell the pass can fill. -/
  mayWrite : Finset (Position d)
  /-- The cells guaranteed filled, per outcome. -/
  mustWrite : Outcome → Finset (Position d)
  /-- Guaranteed cells are possible cells. -/
  must_subset : ∀ o, mustWrite o ⊆ mayWrite
  /-- Cells outside `mayWrite` that no step can fill while the pass is active. -/
  guard : Set (Position d)
  /-- The entry cut puts the pass at its start phase. -/
  start_at : ∀ st, S.Producible st → entry.Holds st → At start st
  /-- **The admitted source states** of the two step laws.  By default every
  producible state (a *universal* pass).  A pass whose step laws hold only where
  no foreign writer is enabled on its rim (a window pass) admits fewer states;
  the composition layer then supplies admission of each source state as
  external evidence (the realized world), never a target admission. -/
  Admitted : S.State → Prop := S.Producible
  /-- Admitted states are producible. -/
  admitted_producible : ∀ st, Admitted st → S.Producible st := by
    intro st h; exact h
  /-- Every legal step from an active phase at an admitted state lands in some phase. -/
  phase_of_step : ∀ q st st', done q = none → Admitted st → At q st →
    S.OneStep st st' → ∃ q', At q' st'
  /-- Where a step from an active phase at an admitted state can land. -/
  step_guard : ∀ q st p t, done q = none → Admitted st → At q st →
    S.CanAttach st p t → p ∈ mayWrite ∨ p ∉ guard
  /-- The declared exit holds at a completed phase. -/
  done_exit : ∀ q st o, At q st → done q = some o → (exit o).Holds st
  /-- The must-residue is present at a completed phase. -/
  done_must : ∀ q st o, At q st → done q = some o →
    ∀ p ∈ mustWrite o, ¬ Configuration.Vacant st.1 p

namespace DeclaredPass

variable {S : System d Label}

/-- The positional effect of a completed pass with outcome `o`. -/
def effect (A : DeclaredPass S) (o : A.Outcome) : Effect d :=
  ⟨A.mayWrite, A.mustWrite o, A.must_subset o⟩

end DeclaredPass

namespace ForcedPrefix

variable {S : System d Label} {N : ℕ}

end ForcedPrefix

namespace DeclaredPass

variable {S : System d Label}

end DeclaredPass

end ATAM

end Tile


