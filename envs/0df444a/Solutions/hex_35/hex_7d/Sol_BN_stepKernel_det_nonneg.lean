-- Prove2me | solution 1 for BN.stepKernel_det_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:37:41.735384+00:00
-- url     : https://prove2.me/submissions/07144cca-72d9-4694-a3fd-e5f3084d7dd2

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Theorems.hex_66.hex_f3.Thm_BN_stepCutoff_mono
import Theorems.hex_c0.hex_b0.Thm_BN_stepKernel_eq_of_cutoff
import Theorems.hex_3f.hex_ce.Thm_BN_det_ones_of_le
import Theorems.hex_7b.hex_30.Thm_BN_strictMono_fin_to_nat_eq

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
open Finset Filter Metric
noncomputable section
namespace BN
theorem _root_.solution {n : ℕ} {a t : Fin n → ℝ}
    (ha : Monotone a) (ht : Monotone t) :
    0 ≤ (stepKernel a t).det := by
  cases n with
  | zero =>
    simp [det_eq_one_of_card_eq_zero (Fintype.card_fin 0)]
  | succ n =>
    let c := stepCutoff a t
    have hcmono : Monotone c := stepCutoff_mono ha
    have hent : ∀ i j, stepKernel a t i j = if c i ≤ (j : ℕ) then (1 : ℝ) else 0 :=
      fun i j => stepKernel_eq_of_cutoff ht i j
    by_cases hzero : ∃ i, c i = n + 1
    · obtain ⟨i, hi⟩ := hzero
      refine (det_eq_zero_of_row_eq_zero i ?_).symm.le
      intro j
      have : ¬ c i ≤ (j : ℕ) := by
        have : (j : ℕ) < n + 1 := j.isLt
        omega
      simp [hent, this]
    by_cases hdup : ∃ i i' : Fin (n + 1), i ≠ i' ∧ c i = c i'
    · obtain ⟨i, i', hne, heq⟩ := hdup
      refine (det_zero_of_row_eq hne ?_).symm.le
      ext j
      simp [hent, heq]
    have hbnd : ∀ i, c i < n + 1 := by
      intro i
      have hne : c i ≠ n + 1 := fun h => hzero ⟨i, h⟩
      have hle : c i ≤ n + 1 := by
        simp only [c, stepCutoff]
        split_ifs with h
        · exact le_of_lt ((stepSupport a t i).min' h).isLt
        · exact le_rfl
      omega
    have hinj : Function.Injective c := by
      intro i i' h
      by_contra hne
      exact hdup ⟨i, i', hne, h⟩
    have hstrict : StrictMono c := hcmono.strictMono_of_injective hinj
    have hci : ∀ i, c i = (i : ℕ) := strictMono_fin_to_nat_eq hstrict hbnd
    have : stepKernel a t =
        Matrix.of fun i j => if i ≤ j then (1 : ℝ) else 0 := by
      ext i j
      rw [hent, hci, Matrix.of_apply]
      exact if_congr Fin.val_fin_le.symm rfl rfl
    rw [this, det_ones_of_le]
    exact zero_le_one
end BN
