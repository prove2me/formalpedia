-- Prove2me | Definitions.hex_97.hex_a9.Def_Tile_ATAM_ResidueLedger
-- name    : Tile_ATAM_ResidueLedger
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:19:16.997528+00:00
-- url     : https://prove2.me/theorems/97a9a37e-61b7-4801-b26e-faacc7dcf18f
-- title:
--   Tile.ATAM.ResidueLedger
-- statement:
--   The occupancy/vacancy ledger of a pass composition.
--
--   Definition layer of module `Tile.ATAM.ResidueLedger` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/ResidueLedger.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_a8.hex_ba.Def_Tile_Geometry_Position
import Definitions.hex_b1.hex_be.Def_Tile_Assembly_Configuration
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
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

variable {d : ℕ}

/-- **The positional requirement of a cut**: the cells that must be occupied
(blockers the pass reads) and the cells that must be vacant (the route still to
be written and the handoff cell). -/
structure CutNeed (d : ℕ) where
  /-- Cells the cut needs occupied. -/
  occupied : Finset (Position d)
  /-- Cells the cut needs vacant. -/
  vacant : Finset (Position d)

namespace CutNeed

/-- A configuration meets a requirement when every required-occupied cell is
occupied and every required-vacant cell is vacant. -/
def Holds {α : Type*} (N : CutNeed d) (c : Configuration (Position d) α) : Prop :=
  (∀ p ∈ N.occupied, ¬ Configuration.Vacant c p) ∧
    (∀ p ∈ N.vacant, Configuration.Vacant c p)

end CutNeed

/-- **The positional effect of a pass**: every cell it can possibly fill, and
the cells it is guaranteed to have filled when it completes.  The handoff cell
a pass exposes is *not* in either set: the next pass owns that placement. -/
structure Effect (d : ℕ) where
  /-- Any cell the pass can fill. -/
  mayWrite : Finset (Position d)
  /-- Cells guaranteed occupied when the pass has completed. -/
  mustWrite : Finset (Position d)
  /-- What is guaranteed is possible. -/
  must_subset : mustWrite ⊆ mayWrite

/-- **The accumulated occupancy/vacancy knowledge** along a history: cells known
occupied (incoming seed and blockers, plus every completed pass's `mustWrite`)
and cells known still vacant (the reserve, minus every completed pass's
`mayWrite`). -/
structure Ledger (d : ℕ) where
  /-- Cells known occupied. -/
  occupied : Finset (Position d)
  /-- Cells known vacant. -/
  vacant : Finset (Position d)
  /-- No cell is known both ways. -/
  disjoint : Disjoint occupied vacant

namespace Ledger

/-- **The ledger while a pass with write set `W` is running**: known-occupied
cells are occupied, and known-vacant cells outside `W` are vacant.  Cells of
`W` are the running pass's business. -/
def Frame {α : Type*} (L : Ledger d) (W : Finset (Position d))
    (c : Configuration (Position d) α) : Prop :=
  (∀ p ∈ L.occupied, ¬ Configuration.Vacant c p) ∧
    (∀ p ∈ L.vacant, p ∉ W → Configuration.Vacant c p)

/-- **Advance the ledger past a completed pass**: known occupied grows by the
must-residue, known vacant shrinks by the may-residue. -/
def advance (L : Ledger d) (E : Effect d) : Ledger d where
  occupied := L.occupied ∪ E.mustWrite
  vacant := L.vacant \ E.mayWrite
  disjoint := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_of_subset_right Finset.sdiff_subset L.disjoint,
      Finset.disjoint_of_subset_left E.must_subset Finset.disjoint_sdiff⟩

/-- **The ledger covers a cut requirement** when every required-occupied cell is
known occupied and every required-vacant cell is known vacant. -/
def Covers (L : Ledger d) (N : CutNeed d) : Prop :=
  N.occupied ⊆ L.occupied ∧ N.vacant ⊆ L.vacant

instance (L : Ledger d) (N : CutNeed d) : Decidable (L.Covers N) := by
  unfold Covers; infer_instance

end Ledger

namespace Ledger

end Ledger

section Diagnostic

variable {σ : Type*}

end Diagnostic

end ATAM

end Tile


