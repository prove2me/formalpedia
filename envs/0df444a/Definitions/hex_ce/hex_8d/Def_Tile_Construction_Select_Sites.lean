-- Prove2me | Definitions.hex_ce.hex_8d.Def_Tile_Construction_Select_Sites
-- name    : Tile_Construction_Select_Sites
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:50:35.879326+00:00
-- url     : https://prove2.me/theorems/ce8da6ae-eb06-496b-bf3e-931ba0e2543d
-- title:
--   Tile.Construction.Select.Sites
-- statement:
--   The R5 SELECT commit sites and the positional §7 layout (P15, A7).
--
--   Definition layer of module `Tile.Construction.Select.Sites` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/Sites.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_9e.hex_fe.Def_Tile_Construction_Model_Repr
import Definitions.hex_d4.hex_be.Def_Tile_Construction_Native_CommitLegal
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

namespace Tile.Construction.Select.Sites

open Tile.Geometry Tile.ATAM Tile.Simulation

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Race.Generated (pos)

/-- The p4 bit station of scan-order flag site `k` (records of `n` tiles, counter width
`w`), counting the row's header station as station `0`. -/
def siteBit (n w k : ℕ) : ℕ := 131 + 180 * w + 6 * k + 6 * (k / n) + 6 * (k / (4 * n))

/-- The number of flag sites of a word with `n` records. -/
def siteCount (n : ℕ) : ℕ := 4 * n * n

/-- Every site's p4 station lies at least 20 stations before the end of the row. -/
theorem siteBit_add_le_wordLength (n w wh k : ℕ) (hk : k < siteCount n) :
    siteBit n w k + 20 ≤ Tile.Construction.Model.Scale.wordLength n w wh := by
  unfold siteCount at hk
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hk
    · exact h
  have h1 : k / n < 4 * n := (Nat.div_lt_iff_lt_mul hn).2 (by
    calc k < 4 * n * n := hk
      _ = 4 * n * n := rfl)
  have h2 : k / (4 * n) < n := (Nat.div_lt_iff_lt_mul (by omega)).2 (by
    calc k < 4 * n * n := hk
      _ = n * (4 * n) := by ring)
  unfold siteBit Tile.Construction.Model.Scale.wordLength
  have hsq : n ^ 2 = n * n := sq n
  have hk' : k < 4 * (n * n) := by
    calc k < 4 * n * n := hk
      _ = 4 * (n * n) := by ring
  rw [hsq]
  generalize n * n = m at hk' ⊢
  omega

/-- One quarter turn `(x, y, z) ↦ (y, -x, z)` (`Tile.Construction.Model.Scale.rot1`, the race
generator's `rot_pos`). -/
def rotQ (p : Position 3) : Position 3 := pos (p 1) (-(p 0)) (p 2)

/-- Side `j`'s frame: `j` quarter turns. -/
def rotQn (j : ℕ) (p : Position 3) : Position 3 := rotQ^[j % 4] p

theorem rotQ_z (p : Position 3) : rotQ p 2 = p 2 := by simp [rotQ, pos]

theorem rotQn_z (j : ℕ) (p : Position 3) : rotQn j p 2 = p 2 := by
  unfold rotQn
  induction j % 4 generalizing p with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, ih, rotQ_z]

/-- The native (side-0) commit cell of site `k`. -/
def commitNative (n k : ℕ) : Position 3 :=
  Tile.Construction.Model.Repr.selectCommitRel (Tile.Construction.Model.Scale.wordLengthR5 n)
      (Tile.Construction.Model.Scale.radiusR5 n)
    (siteBit n (Tile.Construction.Model.Scale.widths n).1 k)

/-- **The SELECT commit cell of site `k` on side `d`**, as a block offset. -/
def station (n : ℕ) (d : Fin 4) (k : ℕ) : Blocks.Offset 3
    (Tile.Construction.Model.Repr.blockScale n) :=
  Tile.Construction.Model.Repr.blockOff n (rotQn d (commitNative n k))

/-- Strictly inside the centred block: every coordinate has absolute value `< c/2`. -/
def Bounded (n : ℕ) (p : Position 3) : Prop :=
  ∀ i, -Tile.Construction.Model.Repr.halfScale n < p i ∧ p i <
      Tile.Construction.Model.Repr.halfScale n

theorem bounded_rotQ {n : ℕ} {p : Position 3} (h : Bounded n p) : Bounded n (rotQ p) := by
  intro i
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  fin_cases i <;> simp [rotQ, pos] <;> omega

theorem bounded_rotQn {n : ℕ} (j : ℕ) {p : Position 3} (h : Bounded n p) :
    Bounded n (rotQn j p) := by
  unfold rotQn
  induction j % 4 generalizing p with
  | zero => exact h
  | succ m ih => rw [Function.iterate_succ_apply]; exact ih (bounded_rotQ h)

theorem scale_eq_two_half (n : ℕ) :
    Blocks.scaleInt (Tile.Construction.Model.Repr.blockScale n) = 2 *
        Tile.Construction.Model.Repr.halfScale n := by
  have hc : Tile.Construction.Model.Scale.scaleR5 n = 34 *
      Tile.Construction.Model.Scale.heightR5 n + 340 :=
    (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  have hs : Blocks.scaleInt (Tile.Construction.Model.Repr.blockScale n) =
      (Tile.Construction.Model.Scale.scaleR5 n : ℤ) := rfl
  unfold Tile.Construction.Model.Repr.halfScale
  rw [hs, hc]
  omega

/-- The integer value of a coordinate of `blockOff`. -/
theorem blockOff_coe (n : ℕ) (p : Position 3) (i : Fin 3) :
    (((Tile.Construction.Model.Repr.blockOff n p i : Fin _) : ℕ) : ℤ) =
      (Tile.Construction.Model.Repr.halfScale n + p i) %
          Blocks.scaleInt (Tile.Construction.Model.Repr.blockScale n) := by
  unfold Tile.Construction.Model.Repr.blockOff
  rw [Blocks.offset_coe, Blocks.offsetInt_apply]
  congr 1
  fin_cases i <;> rfl

theorem blockOff_coe_of_bounded {n : ℕ} {p : Position 3} (h : Bounded n p) (i : Fin 3) :
    (((Tile.Construction.Model.Repr.blockOff n p i : Fin _) : ℕ) : ℤ) =
        Tile.Construction.Model.Repr.halfScale n + p i := by
  rw [blockOff_coe, scale_eq_two_half]
  have := h i
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- **Every native commit cell is strictly inside the block**, for every `n`: its `x` is
between `-(32L + 17)` and `-657`, its `y` is `-a + 17`, its `z` is `0`, and
`c/2 = a + 113 > 32L + 17`. -/
theorem commitNative_bounded (n k : ℕ) (hk : k < siteCount n) :
    Bounded n (commitNative n k) := by
  have hle := siteBit_add_le_wordLength n (Tile.Construction.Model.Scale.widths n).1
      (Tile.Construction.Model.Scale.widths n).2 k hk
  have hrad := (Tile.Construction.Model.Scale.radius_bounds n
      (Tile.Construction.Model.Scale.widths n).1 (Tile.Construction.Model.Scale.widths n).2).1
  have hcl := Tile.Construction.Model.Scale.scaleR5_closed_form n
  have hL : Tile.Construction.Model.Scale.wordLengthR5 n =
      Tile.Construction.Model.Scale.wordLength n (Tile.Construction.Model.Scale.widths n).1
          (Tile.Construction.Model.Scale.widths n).2 := rfl
  have ha : Tile.Construction.Model.Scale.radiusR5 n =
      Tile.Construction.Model.Scale.radius n (Tile.Construction.Model.Scale.widths n).1
      (Tile.Construction.Model.Scale.widths n).2 :=
    rfl
  have hhalf : Tile.Construction.Model.Repr.halfScale n =
      ((Tile.Construction.Model.Scale.scaleR5 n / 2 : ℕ) : ℤ) := rfl
  rw [← hL] at hle
  rw [← hL, ← ha] at hrad
  intro i
  fin_cases i <;>
    simp [commitNative, Tile.Construction.Model.Repr.selectCommitRel, pos, hhalf] <;> omega

theorem station_bounded (n : ℕ) (d : Fin 4) (k : ℕ) (hk : k < siteCount n) :
    Bounded n (rotQn d (commitNative n k)) :=
  bounded_rotQn _ (commitNative_bounded n k hk)

/-- A commit cell is never the race centre: its `z` is `0`, the centre's is `-14`. -/
theorem station_ne_center (n : ℕ) (d : Fin 4) (k : ℕ) (hk : k < siteCount n) :
    station n d k ≠ Tile.Construction.Model.Repr.centerOff n := by
  intro h
  have hz := congrArg (fun o : Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale n) =>
    (((o 2 : Fin _) : ℕ) : ℤ)) h
  unfold station Tile.Construction.Model.Repr.centerOff at hz
  rw [blockOff_coe_of_bounded (station_bounded n d k hk), rotQn_z] at hz
  have hc := Tile.Construction.Model.Repr.centerOff_shift_inBounds n 2
  rw [blockOff_coe, scale_eq_two_half] at hz
  have hcz : (Tile.Construction.Race.Generated.cellPos Tile.Construction.Race.Race.centreCell) 2 =
      -14 := rfl
  have hhalf : (0 : ℤ) ≤ Tile.Construction.Model.Repr.halfScale n := by
      unfold Tile.Construction.Model.Repr.halfScale; omega
  have h14 := Tile.Construction.Model.Repr.shift_inBounds n (z := -14) (by norm_num)
  rw [hcz, Int.emod_eq_of_lt (by omega) (by rw [← scale_eq_two_half]; omega)] at hz
  simp [commitNative, Tile.Construction.Model.Repr.selectCommitRel, pos] at hz

variable {T : Type*} {code : CanonicalTargetCode 2}

/-- The candidate of site `k`: tile `k % n` of the code, for in-range sites. -/
def cand (code : CanonicalTargetCode 2) (n : ℕ) (_d : Fin 4) (k : ℕ) :
    Option (TileType 2 (GluePort code.Label)) :=
  if k < siteCount n then (code.tiles[k % n]?).map code.decodeTile else none

/-- **The positional R5 §7 layout**: centre `Tile.Construction.Model.Repr.centerOff n`, the SELECT
commit cells `station n`, `4n²` sites per side, entry `cand`.  Seed table, side gate and the
take/pass classifiers are parameters. -/
def layout (code : CanonicalTargetCode 2) (n : ℕ)
    (seedOf : T → Option (TileType 2 (GluePort code.Label))) (sideOf : T → Option (Fin 4))
    (IsTake IsPass : Fin 4 → ℕ → T → Prop) (take_not_pass : ∀ d k τ,
        IsTake d k τ → ¬ IsPass d k τ) :
    CommitLayout (Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale n)) T (Fin 4)
      (TileType 2 (GluePort code.Label)) :=
  Tile.Construction.Native.CommitLegal.positionalLayout (Tile.Construction.Model.Repr.centerOff n)
      seedOf sideOf (fun _ => siteCount n)
    (station n) IsTake IsPass take_not_pass (cand code n)

end Tile.Construction.Select.Sites

namespace Tile.Construction.Select.Sites

end Tile.Construction.Select.Sites


