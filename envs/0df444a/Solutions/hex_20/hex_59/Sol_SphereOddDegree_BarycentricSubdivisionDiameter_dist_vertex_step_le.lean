-- Prove2me | solution 1 for SphereOddDegree.BarycentricSubdivisionDiameter.dist_vertex_step_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:35.26984+00:00
-- url     : https://prove2.me/submissions/d9b28edd-6fe3-4758-8251-c7116c39b8c8

import Mathlib
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
import Theorems.hex_ce.hex_a3.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_isBounded_range

set_option autoImplicit true
open scoped BigOperators
open Finset Metric
open SphereOddDegree
open SphereOddDegree.BarycentricSubdivisionDiameter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace SphereOddDegree.BarycentricSubdivisionDiameter
theorem _root_.solution (n : ℕ) (V : Fin (n + 1) → E)
    (π : Equiv.Perm (Fin (n + 1))) (l i : Fin (n + 1)) (hi : i ≤ l) :
    dist (V (π i)) (stepVertices n V π l)
      ≤ (l.val : ℝ) / (l.val + 1) * Metric.diam (Set.range V) := by
  have h_step : V (π i) - (stepVertices n V π l) = (l.val + 1 : ℝ)⁻¹ • ∑ j ∈ Finset.Iic l, (V (π i) - V (π j)) := by
    simp [stepVertices]
    simp [smul_sub, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [inv_smul_smul₀ (Nat.cast_add_one_ne_zero _)]
  have h_norm : ‖∑ j ∈ Finset.Iic l, (V (π i) - V (π j))‖ ≤ l.val * Metric.diam (Set.range V) := by
    have h_bound : ∀ j ∈ (Finset.Iic l).erase i, ‖V (π i) - V (π j)‖ ≤ Metric.diam (Set.range V) := by
      intro j _
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem (isBounded_range n V) (Set.mem_range_self (π i)) (Set.mem_range_self (π j))
    have h_sum := norm_sum_le (Finset.Iic l) (fun j => V (π i) - V (π j))
    have h_zero : ‖V (π i) - V (π i)‖ = 0 := by simp
    have h_split : ∑ j ∈ Finset.Iic l, ‖V (π i) - V (π j)‖ = ∑ j ∈ (Finset.Iic l).erase i, ‖V (π i) - V (π j)‖ := by
      rw [← Finset.sum_erase (Finset.Iic l) h_zero]
    have h_card : ((Finset.Iic l).erase i).card = l.val := by
      rw [Finset.card_erase_of_mem (Finset.mem_Iic.mpr hi), Fin.card_Iic, Nat.add_sub_cancel]
    have h_sum_le : ∑ j ∈ (Finset.Iic l).erase i, ‖V (π i) - V (π j)‖ ≤ l.val * Metric.diam (Set.range V) := by
      have := Finset.sum_le_card_nsmul ((Finset.Iic l).erase i) (fun j => ‖V (π i) - V (π j)‖) (Metric.diam (Set.range V)) (fun j hj => h_bound j hj)
      rwa [h_card, nsmul_eq_mul] at this
    linarith
  rw [dist_eq_norm, h_step, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hl_pos : 0 ≤ (l.val + 1 : ℝ)⁻¹ := by positivity
  have h_le := mul_le_mul_of_nonneg_left h_norm hl_pos
  have h_eq : (l.val + 1 : ℝ)⁻¹ * (l.val * Metric.diam (Set.range V)) = (l.val : ℝ) / (l.val + 1) * Metric.diam (Set.range V) := by
    ring
  linarith
end SphereOddDegree.BarycentricSubdivisionDiameter
