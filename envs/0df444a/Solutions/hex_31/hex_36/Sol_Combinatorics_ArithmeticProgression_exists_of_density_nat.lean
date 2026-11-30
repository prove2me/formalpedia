-- Prove2me | solution 1 for Combinatorics.ArithmeticProgression.exists_of_density_nat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:14:20.938101+00:00
-- url     : https://prove2.me/submissions/0abb5453-dede-424b-bb0c-9008d185208c

module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Pigeonhole
public import Definitions.hex_ae.hex_0b.Def_DensityHalesJewett_Main
public import Definitions.hex_f2.hex_65.Def_DensityHalesJewett_Szemeredi
public import Theorems.hex_b1.hex_83.Thm_DensityHalesJewett_Line_baseEncode_isArithmeticProgression
public import Theorems.hex_09.hex_2f.Thm_DensityHalesJewett_exists_dense_digitBlock
public import Theorems.hex_24.hex_2e.Thm_Combinatorics_Line_exists_of_density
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
open Combinatorics Combinatorics.ArithmeticProgression
namespace Combinatorics.ArithmeticProgression
theorem _root_.solution (k : ℕ) (hk : 3 ≤ k) (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (hn : densityTheoremBound k δ ≤ n) (A : Finset ℕ)
    (hAn : A ⊆ range n) (hAδ : δ * n ≤ #A) :
    ∃ P : ArithmeticProgression ℕ k, P.IsSubset (A : Set ℕ) := by
  classical
  have hk_one : 1 ≤ k := by grind
  let m := Combinatorics.Line.densityTheoremBound k (δ / 2)
  let K := k ^ m
  obtain ⟨q, _, hqA⟩ : ∃ q : ℕ, (q + 1) * K ≤ n ∧
      δ / 2 * K ≤ #(A ∩ Finset.Ico (q * K) ((q + 1) * K)) := by
    refine DensityHalesJewett.exists_dense_digitBlock (one_le_pow₀ hk_one) hδ ?_ A hAn hAδ
    · apply Nat.le_of_ceil_le
      simpa only [densityTheoremBound, m, K] using hn
  let encode (x : Fin m → Fin k) := q * K + (finFunctionFinEquiv x : ℕ)
  let B := Finset.univ.filter fun x : Fin m → Fin k ↦ encode x ∈ A
  let encodeOnB (x : Fin m → Fin k) (_ : x ∈ B) := encode x
  have hBcard : #B = #(A ∩ Finset.Ico (q * K) ((q + 1) * K)) := by
    apply Finset.card_bij encodeOnB
    · intro x hx
      dsimp only [encodeOnB, encode]
      rw [Finset.mem_filter] at hx
      refine Finset.mem_inter.mpr ⟨hx.2, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, ?_⟩⟩
      rw [add_mul, one_mul]
      apply Nat.add_lt_add_left
      exact (finFunctionFinEquiv x).isLt
    · intro x _ y _ hxy
      dsimp only [encodeOnB, encode] at hxy
      exact finFunctionFinEquiv.injective (Fin.ext (Nat.add_left_cancel hxy))
    · intro y hy
      rw [Finset.mem_inter, Finset.mem_Ico] at hy
      have hz : y - q * K < K := by
        rw [Nat.sub_lt_iff_lt_add hy.2.1]
        simpa only [add_mul, one_mul, Nat.add_comm] using hy.2.2
      let z : Fin K := ⟨y - q * K, hz⟩
      let x := finFunctionFinEquiv.symm z
      have hxencode : (finFunctionFinEquiv x : ℕ) = y - q * K :=
        congrArg Fin.val (Equiv.apply_symm_apply finFunctionFinEquiv z)
      dsimp only [encodeOnB, encode]
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · dsimp only [encode]
        rw [hxencode, Nat.add_sub_of_le hy.2.1]
        exact hy.1
      · rw [hxencode, Nat.add_sub_of_le hy.2.1]
  obtain ⟨l, hl⟩ : ∃ l : Combinatorics.Line (Fin k) (Fin m), ∀ x : Fin k, l x ∈ B := by
    apply Combinatorics.Line.exists_of_density (Fin k) (δ / 2)
    · positivity
    · simp [m]
    · rw [Fintype.card_fin, hBcard]
      simpa only [K, Nat.cast_pow] using hqA
  obtain ⟨P, hP⟩ := DensityHalesJewett.Line.baseEncode_isArithmeticProgression hk_one l
  refine ⟨
    { start := q * K + P.start
      diff := P.diff
      diff_ne_zero := P.diff_ne_zero }, ?_⟩
  intro a
  change (q * K + P.start) + (a : ℕ) • P.diff ∈ A
  rw [add_assoc]
  change q * K + P.term a ∈ A
  rw [hP]
  exact (Finset.mem_filter.mp (hl a)).2
end Combinatorics.ArithmeticProgression
