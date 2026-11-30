-- Prove2me | solution 1 for DensityHalesJewett.exists_dense_digitBlock
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:07:26.266551+00:00
-- url     : https://prove2.me/submissions/cde116ce-1466-4627-a7f5-841c7880f0b8

module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Pigeonhole
public import Definitions.hex_ae.hex_0b.Def_DensityHalesJewett_Main
public import Definitions.hex_f2.hex_65.Def_DensityHalesJewett_Szemeredi
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
public import Theorems.hex_78.hex_a8.Thm_DensityHalesJewett_prefixCoordinateSubspace_apply
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber
attribute [local simp] DensityHalesJewett.prefixCoordinateSubspace_apply



set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett
namespace DensityHalesJewett
theorem _root_.solution {K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ)
    {N : ℕ} (hN : 2 * K / δ ≤ N) (A : Finset ℕ) (hAN : A ⊆ Finset.range N)
    (hA : δ * N ≤ #A) :
    ∃ q : ℕ, (q + 1) * K ≤ N ∧
      δ / 2 * K ≤ #(A ∩ Finset.Ico (q * K) ((q + 1) * K)) := by
  let Q := N / K
  let S := A ∩ Finset.range (Q * K)
  have htail : (#(A \ Finset.range (Q * K)) : ℝ) < K := by
    norm_cast
    refine (Finset.card_le_card (t := Finset.Ico (Q * K) N) ?_).trans_lt ?_
    · intro x hx
      rw [Finset.mem_Ico]
      rw [Finset.mem_sdiff, Finset.mem_range] at hx
      exact ⟨Nat.le_of_not_gt hx.2, Finset.mem_range.mp (hAN hx.1)⟩
    · rw [Nat.card_Ico]
      simpa only [Q, Nat.mod_eq_sub_mul_div, Nat.mul_comm] using
        Nat.mod_lt N (Nat.zero_lt_of_lt hK)
  have hS : δ / 2 * N ≤ (#S : ℝ) := by
    rw [← Finset.card_inter_add_card_sdiff A (Finset.range (Q * K))] at hA
    push_cast at hA
    dsimp only [S]
    nlinarith [htail, (div_le_iff₀ hδ).mp hN]
  have hmap : ∀ x ∈ S, x / K ∈ Finset.range Q := by
    intro x hx
    rw [Finset.mem_inter, Finset.mem_range] at hx
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt hK)).2 hx.2)
  obtain ⟨q, hqQ, hq⟩ : ∃ q ∈ Finset.range Q,
      δ / 2 * K ≤ ∑ x ∈ S with x / K = q, (1 : ℝ) := by
    apply Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
      (M := ℝ) (s := S) (t := Finset.range Q) (f := fun x ↦ x / K)
      (w := fun _ ↦ 1) (b := δ / 2 * K) hmap
    · obtain ⟨x, hx⟩ : S.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hSempty
        rw [hSempty, Finset.card_empty, Nat.cast_zero] at hS
        exact not_lt_of_ge hS (mul_pos (by positivity) (lt_of_lt_of_le (by positivity) hN))
      exact ⟨x / K, hmap x hx⟩
    · simp only [Finset.card_range, nsmul_eq_mul, Finset.sum_const, mul_one]
      refine le_trans ?_ hS
      rw [← mul_assoc, mul_comm (Q : ℝ) (δ / 2), mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.div_mul_le_self N K) (by positivity)
  refine ⟨q, ?_, ?_⟩
  · exact (Nat.mul_le_mul_right K (Nat.succ_le_iff.mp (Finset.mem_range.mp hqQ))).trans
      (Nat.div_mul_le_self N K)
  · convert hq using 1
    norm_cast
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    ext x
    dsimp only [S]
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hxA, hxlo, hxhi⟩
      refine ⟨⟨hxA, hxhi.trans_le ?_⟩, ?_⟩
      · exact Nat.mul_le_mul_right K
          (Nat.succ_le_iff.mp (Finset.mem_range.mp hqQ))
      · apply Nat.le_antisymm
        · exact Nat.lt_succ_iff.mp
            ((Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt hK)).2 hxhi)
        · exact (Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt hK)).2 hxlo
    · rintro ⟨⟨hxA, _⟩, hxq⟩
      refine ⟨hxA, ?_, ?_⟩
      · rw [← hxq]
        simpa [Nat.mul_comm] using Nat.mul_div_le x K
      · rw [← hxq]
        exact (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt hK)).mp (Nat.lt_succ_self _)
end DensityHalesJewett
