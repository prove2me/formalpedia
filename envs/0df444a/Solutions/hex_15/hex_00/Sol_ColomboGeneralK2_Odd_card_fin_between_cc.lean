-- Prove2me | solution 1 for ColomboGeneralK2.Odd.card_fin_between_cc
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T01:47:46.920907+00:00
-- url     : https://prove2.me/submissions/5691ed20-90ff-4ff7-94be-242ece563ae6

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_65.hex_7f.Def_ColomboGeneralK2_OddBSplineCollocation
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem solution {n a b : Nat} (hab : a ≤ b) (hbn : b < n) :
    (Finset.univ.filter (fun i : Fin n => a ≤ (i : Nat) ∧ (i : Nat) ≤ b)).card = b + 1 - a := by
  have hset : Finset.univ.filter (fun i : Fin n => a ≤ (i : Nat) ∧ (i : Nat) ≤ b) =
      Finset.Icc (⟨a, by omega⟩ : Fin n) ⟨b, hbn⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, Fin.le_def]
  rw [hset, Fin.card_Icc]
