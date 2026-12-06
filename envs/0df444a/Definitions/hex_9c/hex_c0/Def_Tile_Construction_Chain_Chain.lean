-- Prove2me | Definitions.hex_9c.hex_c0.Def_Tile_Construction_Chain_Chain
-- name    : Tile_Construction_Chain_Chain
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T02:26:49.942674+00:00
-- url     : https://prove2.me/theorems/9cc0e9e4-2a23-4536-8ca0-543792b73092
-- title:
--   Tile.Construction.Chain.Chain
-- statement:
--   Working reset, Q6RET and Q6SEAL are physically forced.
--
--   Definition layer of module `Tile.Construction.Chain.Chain` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/Chain.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_04.hex_9e.Def_Tile_Construction_Chain_Data
import Init.Core
import Init.Data.Bool
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

/-- The port index of the stock. -/
abbrev idx : PortIndex 3 Label := stock.portIndex (N := labelCount)

/-- A template entry as a physical move. -/
def dec (e : Entry) : PhysicalMove 3 Label := stock.decode (N := labelCount) (ent e)

/-- The moves of a list of entries. -/
def mv (L : List Entry) : List (PhysicalMove 3 Label) := L.map dec

/-- The cells of a list of moves. -/
def cellsOf (r : List (PhysicalMove 3 Label)) : Finset (Position 3) :=
  (r.map Prod.fst).toFinset

/-- The position of a template cell at a column. -/
def cp (c : ℤ) (u : Cell) : Position 3 := cellPos (addCell (col c) u)

/-- The remaining route is vacant of the occupied set and has distinct cells. -/
def Fresh (occ : Finset (Position 3)) (r : List (PhysicalMove 3 Label)) : Prop :=
  (r.map Prod.fst).Nodup ∧ ∀ x ∈ r, x.1 ∉ occ

/-- The moves of a piece `(kind, column)`. -/
def pm (x : CKind × ℤ) : List (PhysicalMove 3 Label) := mv (atL (col x.2) (chainTmpl x.1))

/-- The route of a list of pieces. -/
def route : List (CKind × ℤ) → List (PhysicalMove 3 Label)
  | [] => []
  | x :: r => pm x ++ route r

/-- **The step invariant of a list of pieces** from an occupied set: every
piece is followed by a piece at the column offset `dOf`, passes its local
check, finds its local blockers occupied, and the rest satisfies the invariant
with the piece's cells added; the last piece is a single tile. -/
def Steps : Finset (Position 3) → List (CKind × ℤ) → Prop
  | _, [] => True
  | _, [x] => chainTmpl x.1 = [headE x.1]
  | occ, x :: y :: rest =>
      y.2 = x.2 + dOf x.1 y.1 ∧ stepChk x.1 y.1 = true ∧
        (∀ b ∈ blkOf x.1 y.1, cp x.2 b ∈ occ) ∧
        Steps (occ ∪ cellsOf (pm x)) (y :: rest)

/-- The reset pieces `M@i … M@0` and the reset head `HE@1`. -/
def mtail : ℕ → List (CKind × ℤ)
  | 0 => [(.M, 0), (.HE, 1)]
  | i + 1 => (.M, ((i + 1 : ℕ) : ℤ)) :: mtail i

/-- The Q6RET periods `Q@c … Q@c+k` and the terminal `TC@c+k-1`. -/
def qtail : ℤ → ℕ → List (CKind × ℤ)
  | c, 0 => [(.Q, c), (.TC, c - 1)]
  | c, k + 1 => (.Q, c) :: qtail (c + 1) k

/-- The Q6SEAL periods `W@c … W@c-k` and the seal head `HS@c-k`. -/
def wtail : ℤ → ℕ → List (CKind × ℤ)
  | c, 0 => [(.W, c), (.HS, c)]
  | c, k + 1 => (.W, c) :: wtail (c - 1) k

/-- **The pieces of the chain** for `n + 2` Q6SER stations and `m + 1` seal
periods, followed by the exit `X@n-m`. -/
def full (n m : ℕ) : List (CKind × ℤ) :=
  (.P, (n : ℤ) + 2) :: (.F, (n : ℤ) + 1) ::
    (mtail n ++ (qtail 2 n ++ (wtail n m ++ [(.X, (n : ℤ) - m)])))

/-- **The moves of the chain** (the exit excluded). -/
def walkMoves (n m : ℕ) : List (PhysicalMove 3 Label) :=
  route ((.P, (n : ℤ) + 2) :: (.F, (n : ℤ) + 1) :: (mtail n ++ (qtail 2 n ++ wtail n m)))

/-- The exit of the chain: the PROBE6 launch LU. -/
def exitMove (n m : ℕ) : PhysicalMove 3 Label := dec (atE (col ((n : ℤ) - m)) (headE .X))

/-- The guide cells of columns `1 … k`. -/
def guides : ℕ → List Cell
  | 0 => []
  | k + 1 => addCell (col ((k + 1 : ℕ) : ℤ)) (bCell .guide) :: guides k

/-- The seal marks of columns `top, top - 1, …, top - k + 1`. -/
def marks (top : ℤ) : ℕ → List Cell
  | 0 => []
  | k + 1 => addCell (col (top - k)) (bCell .mark) :: marks top k

/-- **The external blockers of the chain.** -/
def blockers (n m : ℕ) : List Cell :=
  addCell (col ((n : ℤ) + 2)) (bCell .qfork) :: addCell (col 0) (bCell .drp) ::
    addCell (col ((n : ℤ) - m)) (bCell .bw) :: (guides (n + 2) ++ marks ((n : ℤ) + 1) (m + 1))

/-- The occupied set of the cut. -/
def blockerSet (n m : ℕ) : Finset (Position 3) := ((blockers n m).map cellPos).toFinset

/-- The column range of an external blocker kind. -/
def RB (n m : ℕ) : BKind → ℤ → Prop
  | .qfork, a => a = n + 2
  | .guide, a => 1 ≤ a ∧ a ≤ n + 2
  | .drp, a => a = 0
  | .mark, a => (n : ℤ) - m + 1 ≤ a ∧ a ≤ n + 1
  | .bw, a => a = (n : ℤ) - m

/-- The column range of a piece kind in `full n m`. -/
def R (n m : ℕ) : CKind → ℤ → Prop
  | .P, a => a = n + 2
  | .F, a => a = n + 1
  | .M, a => 0 ≤ a ∧ a ≤ n
  | .HE, a => a = 1
  | .Q, a => 2 ≤ a ∧ a ≤ n + 2
  | .TC, a => a = n + 1
  | .W, a => (n : ℤ) - m ≤ a ∧ a ≤ n
  | .HS, a => a = (n : ℤ) - m
  | .X, a => a = (n : ℤ) - m

end Tile.Construction.Chain.Chain


