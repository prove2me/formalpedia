-- Prove2me | Definitions.hex_7d.hex_ac.Def_Tile_Construction_Passes_Pace
-- name    : Tile_Construction_Passes_Pace
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T21:03:26.999807+00:00
-- url     : https://prove2.me/theorems/7dac82d6-8c36-4dc5-a3da-5817a965ee33
-- title:
--   Tile.Construction.Passes.Pace
-- statement:
--   The physical PACE pass computes `Tile.Construction.Passes.Out.CarriedWord.pacePass` on the whole.
--
--   Definition layer of module `Tile.Construction.Passes.Pace` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Pace.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_c0.hex_9b.Def_Tile_Construction_Select_Align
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
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

/-- Every symbol of a carried word without `S*` is in the PACE alphabet. -/
theorem rowF_pace (c : Content) (mk : Marks) (hs : mk.sstar = none) :
    ∀ x ∈ rowF c mk, x ∈ paceAlphabet := by
  apply rowF_mem paceAlphabet c mk hs
  · intro x; cases x <;> simp [paceAlphabet]
  · intro x hx; simp [paceAlphabet, hx]
  · intro st r; cases st <;> cases decide (mk.bdag = some r) <;> simp [paceAlphabet]
  · intro x hx
    cases x with
    | SEG l => cases l <;> simp [paceAlphabet]
    | flag m e t => simp [paceAlphabet, flag_mem m e t]
    | _ => simp [InSeg] at hx

theorem paceStep_wk (q : PState) (s : Sym) (h : (paceStep q s).2.wk ≠ 0) :
    q.wk ≠ 0 ∨ isBstar s = true := by
  cases s with
  | B st dg =>
      cases st
      · simp only [paceStep, Bool.false_eq_true, if_false] at h
        split_ifs at h with h1
        · left; omega
        · exact Or.inl h
      · exact Or.inr rfl
  | _ => exact Or.inl h

/-- **At most one `B*` makes an admissible PACE run.** -/
theorem admRun_pace : ∀ (w : List Sym) (q : PState),
    (q.wk ≠ 0 → w.countP isBstar = 0) → w.countP isBstar ≤ 1 → AdmRun paceStep paceAdm q w
  | [], _ => fun _ _ => trivial
  | s :: w, q => by
      intro hb cb
      simp only [List.countP_cons] at hb cb
      refine ⟨?_, admRun_pace w _ ?_ (by split at cb <;> omega)⟩
      · cases s with
        | B st dg =>
            cases st
            · rfl
            · by_contra hq
              have : q.wk ≠ 0 := by simpa [paceAdm] using hq
              have := hb this
              simp [isBstar] at this
        | _ => rfl
      · intro h
        rcases paceStep_wk q s h with h1 | h1
        · have := hb h1; split at this <;> omega
        · rw [h1, if_pos rfl] at cb; omega

/-- **Every carried word is an admissible PACE run.** -/
theorem admRun_rowF_pace (c : Content) (mk : Marks) :
    AdmRun paceStep paceAdm pq0 (rowF c mk) := by
  apply admRun_pace _ pq0 (fun h => absurd rfl h)
  rw [countP_rowF isBstar rfl]
  exact render_countP_Bstar c mk

namespace BF

/-- The PACE code table with (phase, `PState`) keys. -/
def paceCodeS : List ((Ph × PState) × ℕ) :=
  paceCode.map fun x => ((x.1, ⟨x.2.1.1, x.2.1.2⟩), x.2.2)

theorem pace_endCheck : data.endScanCheckB (keyG paceKey) kid paceCodeS = true := by
  rw [← Data.endScanCheckB_eq_tree data treeOK]
  decide +kernel

theorem pace_headerCheck : data.headerScanCheckB paceCodeS paceStart (ph0, pq0) = true := by
  decide +kernel

theorem pace_start : paceStart < data.n := by decide +kernel

end BF

end Tile.Construction.Select.Select


