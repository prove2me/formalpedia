-- Prove2me | Definitions.hex_42.hex_9d.Def_Tile_Construction_Transport_RenderFields
-- name    : Tile_Construction_Transport_RenderFields
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:32:00.799541+00:00
-- url     : https://prove2.me/theorems/429db239-fd77-4419-b7dc-5886565ade1b
-- title:
--   Tile.Construction.Transport.RenderFields
-- statement:
--   Rendered content is determined by the bit row (`docs/r5-transport-proof.md` §1.7, W6).
--
--   Definition layer of module `Tile.Construction.Transport.RenderFields` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Transport/RenderFields.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_4b.hex_ad.Def_Tile_Construction_Passes_Out_CarriedWord
import Aesop.Search.Queue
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
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz

set_option autoImplicit false

namespace Tile.Construction.Transport.RenderFields

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

/-- Two contents render alike: same record count, digits, counters, probe, and segment tables on
the records `1..n` that `render` lays out. -/
def RenderedEq (c c' : Content) : Prop :=
  c.n = c'.n ∧ c.dig = c'.dig ∧ c.cb = c'.cb ∧ c.probe = c'.probe ∧
    ∀ r s, 1 ≤ r → r ≤ c.n → c.tab r s = c'.tab r s

theorem recSyms_congr {c c' : Content} (mk : Marks) (r : ℕ) (h : c.tab r = c'.tab r) :
    recSyms c mk r = recSyms c' mk r := by
  simp only [recSyms, segsOf, segSyms, h]

theorem recsFrom_succ (c : Content) (mk : Marks) (r k : ℕ) :
    recsFrom c mk r (k + 1) = recSyms c mk r ++ recsFrom c mk (r + 1) k := rfl

theorem recsFrom_congr {c c' : Content} (mk : Marks) :
    ∀ (r k : ℕ), (∀ i s, r ≤ i → i < r + k → c.tab i s = c'.tab i s) →
      recsFrom c mk r k = recsFrom c' mk r k
  | _, 0, _ => rfl
  | r, k + 1, h => by
      rw [recsFrom_succ, recsFrom_succ, recSyms_congr mk r
          (funext fun s => h r s le_rfl (by omega)),
        recsFrom_congr mk (r + 1) k (fun i s h1 h2 => h i s (by omega) (by omega))]

/-- **render_congr**: `render` reads only the fields of `RenderedEq`. -/
theorem render_congr {c c' : Content} (h : RenderedEq c c') (mk : Marks) :
    render c mk = render c' mk := by
  obtain ⟨hn, hd, hcb, hp, ht⟩ := h
  unfold render preSyms postSyms
  rw [recsFrom_congr mk 1 c.n (fun i s h1 h2 => ht i s h1 (by omega)), hn, hd, hcb, hp]

/-- One six-bit chunk of a bit row, read back. -/
inductive Tok
  | bit (x : Bool)
  | S (st : Bool)
  | B (st dg : Bool)
  | SEG (l : Bool)
  | D (x : Bool)
  | F (m : Mark) (em t : Bool)
  | E
  deriving DecidableEq

/-- The chunks of one symbol (`cnt b a` is two BIT chunks). -/
def symToks : Sym → List Tok
  | .D x => [.D x]
  | .cnt b a => [.bit b, .bit a]
  | .S st => [.S st]
  | .B st dg => [.B st dg]
  | .SEG l => [.SEG l]
  | .flag m em t => [.F m em t]
  | .P x => [.bit x]
  | .E => [.E]

/-- The chunk list of a word. -/
def toks (l : List Sym) : List Tok := l.flatMap symToks

/-- The Figure-13 mark of the flag bits `p1 p2` (`n ↦ 00`, `y ↦ 10`, `f ↦ 11`). -/
def markOf (a b : Bool) : Mark := if a then (if b then .f else .y) else .n

/-- Read one six-bit chunk (`Tile.Construction.Select.Select.enc`, `encF`). -/
def chunk : Bool → Bool → Bool → Bool → Bool → Bool → Tok
  | true, a, b, em, t, _ => .F (markOf a b) em t
  | false, false, false, false, x, _ => .bit x
  | false, false, false, true, st, _ => .S st
  | false, false, true, false, _, _ => .E
  | false, false, true, true, st, dg => .B st dg
  | false, true, false, false, l, _ => .SEG l
  | false, true, false, true, x, _ => .D x
  | false, true, true, _, _, _ => .E

/-- Read a bit row six bits at a time. -/
def decode : List Bool → List Tok
  | a :: b :: c :: d :: e :: f :: rest => chunk a b c d e f :: decode rest
  | _ => []

/-- Erase the mark bits of a chunk. -/
def erase : Tok → Tok
  | .S _ => .S false
  | .B _ _ => .B false false
  | .SEG _ => .SEG false
  | .F m _ _ => .F m false false
  | t => t

/-- The shape of a word. -/
def shape (l : List Sym) : List Tok := (toks l).map erase

/-- The BIT chunks of a counter. -/
def pairToks : List (Bool × Bool) → List Tok
  | [] => []
  | p :: k => .bit p.1 :: .bit p.2 :: pairToks k

/-- The shape of `CB`. -/
def cbShape : List (List (Bool × Bool)) → List Tok
  | [] => []
  | k :: ks => .S false :: (pairToks k ++ cbShape ks)

/-- The flag tokens of a segment, marks erased. -/
def flagShape (ms : List Mark) : List Tok := ms.map fun m => .F m false false

/-- The shape of one segment. -/
def segShape (ms : List Mark) : List Tok := .SEG false :: flagShape ms

/-- The shape of record `r`. -/
def recShape (c : Content) (r : ℕ) : List Tok :=
  .B false false :: (segShape (c.tab r 0) ++ (segShape (c.tab r 1) ++
    (segShape (c.tab r 2) ++ segShape (c.tab r 3))))

/-- The shape of records `r, …, r+k-1`. -/
def recsShape (c : Content) : ℕ → ℕ → List Tok
  | _, 0 => []
  | r, k + 1 => recShape c r ++ recsShape c (r + 1) k

/-- The shape of a render. -/
def renderShape (c : Content) : List Tok :=
  .D c.dig.1 :: .D c.dig.2 :: (cbShape c.cb ++ (.S false :: .B false false ::
    (recsShape c 1 c.n ++ (.S false :: (c.probe.map Tok.bit ++ [.S false, .E])))))

/-- A BIT chunk. -/
def IsBit : Tok → Prop
  | .bit _ => True
  | _ => False

/-- A flag chunk. -/
def IsF : Tok → Prop
  | .F _ _ _ => True
  | _ => False

end Tile.Construction.Transport.RenderFields


