-- Prove2me | solution 1 for ExplicitCost.recursionPluggedFrom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:32:06.695198+00:00
-- url     : https://prove2.me/submissions/7478662e-6d1b-48e2-8ecc-b44b5af88390

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_db.hex_e2.Def_CountedRecursion_EndBounds
import Mathlib.Tactic
import Definitions.hex_08.hex_2f.Def_CountedRecursion_EndPlugged
import Theorems.hex_71.hex_2f.Thm_ExplicitCost_sizeBound_mono
import Theorems.hex_d5.hex_e0.Thm_ExplicitCost_size_tableQuery
import Theorems.hex_c7.hex_88.Thm_ExplicitCost_tableQuery_le
import Theorems.hex_a6.hex_9e.Thm_ExplicitCost_timeBound_mono
import Theorems.hex_42.hex_5c.Thm_Groundwork_PolyT_elim
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.length



set_option autoImplicit false
section
section
open ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.GridNet Eight Eight.SecNetworks Eight.Level Eight.ViaGrouping Paper QueryMachines Printed
namespace ExplicitCost
theorem _root_.solution : RecursionPluggedFrom := by
  intro hU hP hO c
  obtain ⟨C₀, h⟩ := hU c
  refine ⟨C₀ + 1, fun ρ x₀ D Alg hA hS l lam B W hlam hB hW => ?_⟩
  obtain ⟨T, S, run, hT, hS'⟩ := h ρ x₀ D hS l lam B W hlam hB hW
  -- the price of a query to the tables is raised from 1 to 3
  have run3 : (recursion c x₀).Within (Sum.elim (answersOf (Levels.Gen.K x₀ l) lam W) fun g => if g.1.length ≤ lamMax ρ c x₀ l lam B then D.oracle g else none)
      (Sum.elim (fun _ => 1 + 2) (PiecesCounted.price c)) (top l lam B) (3 * T) S (.inl (clique (Levels.Gen.K x₀ l) lam fun w => W w.val).value) := by
    refine hP _ _ _ _ _ _ (upPrices c 1) _ _ T S 3 _ (by norm_num) (fun x => ?_) run
    cases x with
    | inl q => exact le_rfl
    | inr g => exact Nat.le_mul_of_pos_left _ (by norm_num)
  -- the queries to the pieces are answered by the algorithm
  have fin := hO TableQuery Ctx Ans (recursion c x₀) Alg D c hA.computes (answersOf (Levels.Gen.K x₀ l) lam W) (fun _ => 1) (top l lam B) (3 * T) S (lamMax ρ c x₀ l lam B)
    (Levels.Gen.K x₀ l + 2 * Levels.Gen.K x₀ l * lam + B + 3) _ (fun x v hx => size_tableQuery hW hx) run3
  refine ⟨_, _, fin, ?_, ?_⟩
  · have := timeBound_mono ρ hS.x₀_ge l hlam hB (Nat.le_succ C₀)
    push_cast
    linarith
  · have h1 := sizeBound_mono hS.x₀_ge l hlam hB (Nat.le_succ C₀)
    have h2 := tableQuery_le hS.x₀_ge l hlam hB (Nat.le_add_left 1 C₀)
    have e : ((S + PiecesCounted.room c (lamMax ρ c x₀ l lam B) + (Levels.Gen.K x₀ l + 2 * Levels.Gen.K x₀ l * lam + B + 3) + 4 : ℕ) : ℝ) =
        S + PiecesCounted.room c (lamMax ρ c x₀ l lam B) + ((Levels.Gen.K x₀ l + 2 * Levels.Gen.K x₀ l * lam + B + 3 + 4 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [e]
    linarith
end ExplicitCost
