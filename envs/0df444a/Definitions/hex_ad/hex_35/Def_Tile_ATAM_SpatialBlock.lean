-- Prove2me | Definitions.hex_ad.hex_35.Def_Tile_ATAM_SpatialBlock
-- name    : Tile_ATAM_SpatialBlock
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:18:33.450362+00:00
-- url     : https://prove2.me/theorems/ad35fca7-fbc3-43be-8242-13744cf5df81
-- title:
--   Tile.ATAM.SpatialBlock
-- statement:
--   Cross-block safety: a block's forced prefix survives the other blocks.
--
--   Definition layer of module `Tile.ATAM.SpatialBlock` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/SpatialBlock.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_8a.hex_66.Def_Tile_ATAM_System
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

namespace Tile.Construction.Probe.CrossBlock

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

section Window

variable {U : System d Label}

variable {N : ℕ}

namespace WindowRun

end WindowRun

end Window

/-- **A block of the whole-plane assembly.**

* `own`: the cells the block owns (only this block ever places there);
* `input`: cells owned by other blocks that this block reads (handoff ports);
* `exits`: the declared exit faces `(p, f)`: the block's tile at `p + f` may
  bond into the foreign cell `p`;
* `port s`: the tiles this block may hold at an owned cell `s`, and the tiles it
  accepts at an input cell `s`;
* `reach`: the block's reachable contents, raw assemblies on its view;
* `arrivalRel y s t`: the block's rely on its environment: the arrivals of `t`
  on the input cell `s` it accepts from the local content `y` (the source analysis (a)).
  Default: every arrival (the legacy uncorrelated closure). -/
structure Block (d : ℕ) (Label : Type*) where
  /-- Owned cells. -/
  own : Set (Position d)
  /-- Input cells (owned by other blocks, read by this one). -/
  input : Set (Position d)
  /-- Declared exit faces: `(p, f)` with the source tile at `p + f`. -/
  exits : Set (Position d × Direction d)
  /-- Port alphabet per cell. -/
  port : Position d → Set (TileType d (GluePort Label))
  /-- Reachable contents of the view. -/
  reach : Set (RawAssembly d (GluePort Label))
  /-- The arrivals on input cells the block relies on (default: all). -/
  arrivalRel : RawAssembly d (GluePort Label) → Position d → TileType d (GluePort Label) → Prop :=
    fun _ _ _ => True

namespace Block

/-- The view of a block: its owned cells and its input cells. -/
def view (B : Block d Label) : Set (Position d) := {q | q ∈ B.own ∨ q ∈ B.input}

omit [DecidableEq Label] in
/-- **An output step of a block** (its guarantee): from a reachable content,
a placement on a vacant owned cell that stays reachable. -/
def OutputStep (B : Block d Label) (y : RawAssembly d (GluePort Label)) (p : Position d)
    (t : TileType d (GluePort Label)) : Prop :=
  y ∈ B.reach ∧ p ∈ B.own ∧ y p = none ∧ y.place p t ∈ B.reach

end Block

open Block

omit [DecidableEq Label] in
/-- Two local contents agree on the cells both blocks see. -/
def AgreeViews (A B : Block d Label) (yA yB : RawAssembly d (GluePort Label)) : Prop :=
  ∀ q, q ∈ A.view → q ∈ B.view → yA q = yB q

omit [DecidableEq Label] in
/-- **Arrival compatibility** (the source analysis (a)): every output step of an owner,
paired with a reachable content of a reader agreeing with it on the shared
cells, is an arrival the reader relies on. -/
def ArrivalCompatible {ι : Type*} (blk : ι → Block d Label) : Prop :=
  ∀ a b ya yb p t, yb ∈ (blk b).reach → AgreeViews (blk a) (blk b) ya yb →
    (blk a).OutputStep ya p t → p ∈ (blk b).input → (blk b).arrivalRel yb p t

/-- **Compatibility of a family of blocks.**  Owned sets are pairwise disjoint;
every declared exit face lands on a cell owned by a block that reads the source
cell as an input; a block reading an input cell accepts every tile the owner
may hold there (`port_ok`, the alphabet); and every output step of an owner is
an arrival every reader relies on (`arrivals`, the protocol; kept apart from
`port_ok` so an alphabet error and a timing error are told apart). -/
structure Compatible {ι : Type*} (blk : ι → Block d Label) : Prop where
  /-- Owned sets are pairwise disjoint. -/
  disjoint : ∀ b c, b ≠ c → ∀ p ∈ (blk b).own, p ∉ (blk c).own
  /-- Exit faces are declared handoffs. -/
  exits_ok : ∀ c p f, (p, f) ∈ (blk c).exits →
    ∃ b, p ∈ (blk b).own ∧ Position.translate f.step p ∈ (blk b).input
  /-- Port alphabets match along inputs. -/
  port_ok : ∀ b c s, s ∈ (blk b).own → s ∈ (blk c).input → (blk b).port s ⊆ (blk c).port s
  /-- Every owner's guarantee meets every reader's rely (`ArrivalCompatible`). -/
  arrivals : ArrivalCompatible blk

section Joint

variable {U : System d Label} {ι : Type*} {blk : ι → Block d Label}

end Joint

namespace Block

end Block

namespace Block

variable {U : System d Label} {N : ℕ}

end Block

section Contacts

variable {ι : Type*}

variable {R : ι → Set (Position d)} {H : ι → ι → Position d → Direction d → Prop}

end Contacts

end Tile.Construction.Probe.CrossBlock


