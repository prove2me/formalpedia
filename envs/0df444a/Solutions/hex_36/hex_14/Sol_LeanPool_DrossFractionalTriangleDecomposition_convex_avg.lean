-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.convex_avg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:27:36.866481+00:00
-- url     : https://prove2.me/submissions/d3e2337f-e49d-4efa-be98-f9752f41fe42

module
public import Definitions.hex_74.hex_4e.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutPartnerCount
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Definitions.hex_d1.hex_2c.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutDensity

set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution {α : Type*} {A : Finset α} (hA : A.Nonempty) (T : α → ℝ) (c₀ : ℝ) :
    (A.card : ℝ) * ((∑ e ∈ A, T e / A.card) * ((∑ e ∈ A, T e / A.card) - c₀))
      ≤ ∑ e ∈ A, T e * (T e - c₀) := by
  have hcard : (0 : ℝ) < A.card := by exact_mod_cast (Finset.card_pos.mpr hA)
  have havg_sq := (sum_div_card_sq_le_sum_sq_div_card (s := A) (f := T))
  have havg : (∑ e ∈ A, T e / A.card) = (∑ e ∈ A, T e) / A.card := by rw [Finset.sum_div]
  have hlin : (A.card : ℝ) * ((∑ e ∈ A, T e) / A.card) = ∑ e ∈ A, T e := by field_simp
  have hquad : (A.card : ℝ) * (((∑ e ∈ A, T e) / A.card) ^ 2) ≤ ∑ e ∈ A, T e ^ 2 := by
    calc _ ≤ (A.card : ℝ) * ((∑ e ∈ A, T e ^ 2) / A.card) :=
            mul_le_mul_of_nonneg_left havg_sq hcard.le
      _ = _ := by field_simp
  have hlhs : (A.card : ℝ) * ((∑ e ∈ A, T e / A.card) * ((∑ e ∈ A, T e / A.card) - c₀))
      = (A.card : ℝ) * (((∑ e ∈ A, T e) / A.card) ^ 2) - c₀ * (∑ e ∈ A, T e) := by
    rw [havg]
    calc _ = (A.card : ℝ) * (((∑ e ∈ A, T e) / A.card) ^ 2)
              - c₀ * ((A.card : ℝ) * ((∑ e ∈ A, T e) / A.card)) := by ring
      _ = _ := by rw [hlin]
  have hexpand : (∑ e ∈ A, T e * (T e - c₀)) = (∑ e ∈ A, T e ^ 2) - c₀ * (∑ e ∈ A, T e) := by
    simp_rw [mul_sub, mul_comm (T _) c₀, ← pow_two]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hlhs, hexpand]; linarith
end LeanPool.DrossFractionalTriangleDecomposition
