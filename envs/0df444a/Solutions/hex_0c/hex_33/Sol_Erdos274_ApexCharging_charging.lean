-- Prove2me | solution 1 for Erdos274.ApexCharging.charging
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:26:40.628716+00:00
-- url     : https://prove2.me/submissions/52a32220-20d3-407f-a99e-345ac61632fc

module
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Order.UpperLower.Closure
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Theorems.hex_bf.hex_31.Thm_Erdos274_ApexCharging_eq_of_add_single_eq
public import Theorems.hex_52.hex_67.Thm_Erdos274_ApexCharging_block_mem_defect
public import Theorems.hex_20.hex_11.Thm_Erdos274_ApexCharging_block_ne_apexI
public import Theorems.hex_b2.hex_7c.Thm_Erdos274_ApexCharging_w_single
public import Theorems.hex_9f.hex_13.Thm_Erdos274_ExpWeight_W_empty
public import Theorems.hex_8b.hex_ed.Thm_Erdos274_ExpWeight_W_finset
public import Theorems.hex_9b.hex_16.Thm_Erdos274_ExpWeight_W_mono
public import Theorems.hex_a1.hex_32.Thm_Erdos274_ExpWeight_W_union_of_disjoint
public import Theorems.hex_a8.hex_23.Thm_Erdos274_ExpWeight_w_add
attribute [local simp] Erdos274.ExpWeight.W_empty



set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ApexCharging
open Set ExpWeight
open scoped ENNReal
variable {ι : Type*}
variable [DecidableEq ι] {i j : ι} {t : ℕ}
variable [Fintype ι]
namespace Erdos274.ApexCharging
theorem _root_.solution (r : ι → ℝ≥0∞) {H₀ A B : Finset (ι → ℕ)}
    (hH₀ : IsAntichain (· ≤ ·) (H₀ : Set (ι → ℕ))) (hij : i ≠ j) :
    (∑ m ∈ Finset.range t, r i ^ m)
        * W r (((H₀ \ A).image (· + Pi.single j 1) : Finset (ι → ℕ))
            ∩ defect (up H₀) (Pi.single i t) (Pi.single j 1))
      + W r ((((H₀ \ B).image (· + Pi.single i t) : Finset (ι → ℕ)) \
            ((H₀ \ A).image (· + Pi.single j 1) : Finset (ι → ℕ)))
            ∩ defect (up H₀) (Pi.single i t) (Pi.single j 1))
      ≤ W r (defect (up H₀) (Pi.single i t) (Pi.single j 1)) := by
  classical
  set D := defect (up (H₀ : Set (ι → ℕ))) (Pi.single i t) (Pi.single j 1) with hD
  set Z₇ := (H₀ \ A).image (· + Pi.single j 1) with hZ₇
  set Z₈ := (H₀ \ B).image (· + Pi.single i t) with hZ₈
  set X := Z₇.filter (· ∈ D) with hX
  set Y := (Z₈ \ Z₇).filter (· ∈ D) with hY
  set f : (ι → ℕ) × ℕ → ι → ℕ := fun p ↦ p.1 + Pi.single i p.2 with hf
  set Bl := (X ×ˢ Finset.range t).image f with hBl
  have hXcoe : (X : Set (ι → ℕ)) = (Z₇ : Set (ι → ℕ)) ∩ D := by
    ext x; simp [hX]
  have hYcoe : (Y : Set (ι → ℕ)) = ((Z₈ : Set (ι → ℕ)) \ Z₇) ∩ D := by
    ext x; simp [hY, and_assoc]
  have hXmem : ∀ x ∈ X, ∃ h ∈ H₀, x = h + Pi.single j 1 ∧ x ∈ D := by
    intro x hx
    obtain ⟨hxZ, hxD⟩ := Finset.mem_filter.1 hx
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hxZ
    exact ⟨h, (Finset.mem_sdiff.1 hh).1, rfl, hxD⟩
  have hinj : Set.InjOn f (X ×ˢ Finset.range t : Finset _) := by
    rintro ⟨x, m⟩ hp ⟨x', m'⟩ hp' hfe
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hp hp'
    obtain ⟨h, hh, rfl, -⟩ := hXmem x hp.1
    obtain ⟨h', hh', rfl, -⟩ := hXmem x' hp'.1
    have : h + Pi.single i m = h' + Pi.single i m' := by
      have := hfe
      simp only [hf] at this
      rw [add_right_comm, add_right_comm h'] at this
      exact add_right_cancel this
    obtain ⟨rfl, rfl⟩ := eq_of_add_single_eq hH₀ hh hh' this
    rfl
  have hBlD : (Bl : Set (ι → ℕ)) ⊆ D := by
    intro z hz
    obtain ⟨⟨x, m⟩, hp, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨hx, hm⟩ := Finset.mem_product.1 hp
    obtain ⟨h, hh, rfl, hxD⟩ := hXmem x hx
    exact block_mem_defect hH₀ hij hh hxD (Finset.mem_range.1 hm)
  have hdisj : Disjoint (Bl : Set (ι → ℕ)) (Y : Set (ι → ℕ)) := by
    rw [Set.disjoint_left]
    intro z hz hzY
    obtain ⟨⟨x, m⟩, hp, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨hx, hm⟩ := Finset.mem_product.1 hp
    obtain ⟨h, hh, rfl, hxD⟩ := hXmem x hx
    obtain ⟨hzZ, -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hzY)
    obtain ⟨hz8, hz7⟩ := Finset.mem_sdiff.1 hzZ
    obtain ⟨h', hh', he⟩ := Finset.mem_image.1 hz8
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · apply hz7
      simp only [hf, Pi.single_zero, add_zero]
      exact (Finset.mem_filter.1 hx).1
    · exact block_ne_apexI hH₀ hij (Finset.mem_sdiff.1 hh').1 hxD hm0 he.symm
  have hWBl : W r (Bl : Set (ι → ℕ))
      = (∑ m ∈ Finset.range t, r i ^ m) * W r (X : Set (ι → ℕ)) := by
    rw [W_finset, W_finset, Finset.sum_image hinj, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [hf, w_add, w_single, mul_comm, Finset.sum_mul]
  calc (∑ m ∈ Finset.range t, r i ^ m) * W r ((Z₇ : Set (ι → ℕ)) ∩ D)
        + W r (((Z₈ : Set (ι → ℕ)) \ Z₇) ∩ D)
      = W r (Bl : Set (ι → ℕ)) + W r (Y : Set (ι → ℕ)) := by rw [hWBl, hXcoe, hYcoe]
    _ = W r ((Bl : Set (ι → ℕ)) ∪ Y) := (W_union_of_disjoint hdisj).symm
    _ ≤ W r D := W_mono (Set.union_subset hBlD (by rw [hYcoe]; exact Set.inter_subset_right))
end Erdos274.ApexCharging
