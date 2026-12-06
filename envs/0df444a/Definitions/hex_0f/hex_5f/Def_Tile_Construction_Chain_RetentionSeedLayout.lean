-- Prove2me | Definitions.hex_0f.hex_5f.Def_Tile_Construction_Chain_RetentionSeedLayout
-- name    : Tile_Construction_Chain_RetentionSeedLayout
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:07:20.629807+00:00
-- url     : https://prove2.me/theorems/0f5f1f94-b2ba-4da5-98fb-ddf3e1976cab
-- title:
--   Tile.Construction.Chain.RetentionSeedLayout
-- statement:
--   The affine layout of the R5 macroseed.
--
--   Definition layer of module `Tile.Construction.Chain.RetentionSeedLayout` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/RetentionSeedLayout.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_a1.hex_a6.Def_Tile_Construction_Chain_RetentionCommit
import Aesop.Search.Queue
import Batteries.Data.Fin.Lemmas
import Init.Core
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Relation
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionSeedLayout

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome Tile.Construction.Chain.RetentionCommit

open Tile.Construction.Model.Scale (Pt)

/-- An axis-aligned box `[lo, hi]` of signed seed-centred offsets, with the block
offset `K` (from the seed block) that its cells lie in. -/
structure SeedBox where
  lo : Pt
  hi : Pt
  K : Pt

/-- `r` lies in the box. -/
def InBox (B : SeedBox) (r : Pt) : Prop :=
  B.lo.1 ≤ r.1 ∧ r.1 ≤ B.hi.1 ∧ B.lo.2.1 ≤ r.2.1 ∧ r.2.1 ≤ B.hi.2.1 ∧
    B.lo.2.2 ≤ r.2.2 ∧ r.2.2 ≤ B.hi.2.2

/-- The eight boxes of the R5 macroseed, in the seed block's signed frame, with
`H = c/2` and `L` the word length.  Sides 0..3 (branches into the neighbours
`(0,1,0)`, `(-1,0,0)`, `(0,-1,0)`, `(1,0,0)`), for each first the part in the seed
block and then the part in the neighbour. -/
def seedBoxes (n : ℕ) : List SeedBox :=
  let H := Tile.Construction.Model.Repr.halfScale n
  let L := Lz n
  [ ⟨(0, 0, -32), (0, H - 1, -14), (0, 0, 0)⟩,
    ⟨(-32 * L - 58, H, -32), (0, H + 139, 18), (0, 1, 0)⟩,
    ⟨(-H, 0, -32), (0, 0, -14), (0, 0, 0)⟩,
    ⟨(-H - 139, -32 * L - 58, -32), (-H - 1, 0, 18), (-1, 0, 0)⟩,
    ⟨(0, -H, -32), (0, 0, -14), (0, 0, 0)⟩,
    ⟨(0, -H - 139, -32), (32 * L + 58, -H - 1, 18), (0, -1, 0)⟩,
    ⟨(0, 0, -32), (H - 1, 0, -14), (0, 0, 0)⟩,
    ⟨(H, 0, -32), (H + 139, 32 * L + 58, 18), (1, 0, 0)⟩ ]

/-- The offset of `r` inside block `K`: `r - c·K`. -/
def local_ (n : ℕ) (K r : Pt) : Pt :=
  (r.1 - Tile.Construction.Model.Scale.scaleR5 n * K.1, r.2.1 -
      Tile.Construction.Model.Scale.scaleR5 n * K.2.1,
    r.2.2 - Tile.Construction.Model.Scale.scaleR5 n * K.2.2)

variable {SL : Type} [DecidableEq SL]

/-- **The layout hypothesis**: every occupied seed cell is the placement of a signed
offset in one of the eight boxes. -/
def SeedLayout (n : ℕ) (p₀ : Position 3) (S : System 3 SL) : Prop :=
  ∀ p : Position 3, S.seedState.1 p ≠ none →
    ∃ B ∈ seedBoxes n, ∃ r : Pt, InBox B r ∧ p = at_ n p₀ r

end Tile.Construction.Chain.RetentionSeedLayout


