-- Prove2me | solution 1 for Erdos274.SevenJoin.ncard_div_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:10:00.664348+00:00
-- url     : https://prove2.me/submissions/95b5317c-afec-423d-8e60-5b972def1b70

module
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Mathlib.Algebra.BigOperators.Field
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
public import Theorems.hex_9f.hex_13.Thm_Erdos274_ExpWeight_W_empty
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
attribute [local simp] Erdos274.ExpWeight.W_empty
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorMass_singleton
attribute [local simp] Erdos274.mass_empty



set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenJoin
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight
open scoped ENNReal NNReal Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)
omit [Fintype G]
namespace Erdos274.SevenJoin
theorem _root_.solution [Finite G] (Ω : Set (G ⧸ F)) (T : Finset κ)
    (hΩ : Nat.card F * Ω.ncard ≤ ∑ j ∈ T, Nat.card (C.parts j)) :
    ((Ω.ncard : ℝ≥0) / F.index : ℝ≥0) ≤ ∑ j ∈ T, ((C.parts j).index : ℝ≥0)⁻¹ := by
  rw [← NNReal.coe_le_coe]
  push_cast
  have hn0 : (0 : ℝ) < F.index := by
    exact_mod_cast Nat.pos_of_ne_zero F.index_ne_zero_of_finite
  have hG : (Nat.card F : ℝ) * F.index = Nat.card G := by
    exact_mod_cast Subgroup.card_mul_index F
  have hterm : ∀ j, ((C.parts j).index : ℝ)⁻¹ = Nat.card (C.parts j) / Nat.card G := fun j ↦ by
    have h : (Nat.card (C.parts j) : ℝ) * (C.parts j).index = Nat.card G := by
      exact_mod_cast (C.parts j).card_mul_index
    have hi : ((C.parts j).index : ℝ) ≠ 0 := by
      exact_mod_cast (C.parts j).index_ne_zero_of_finite
    have hc : (Nat.card (C.parts j) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α := C.parts j)).ne'
    rw [← h]
    field_simp
  simp only [hterm, ← Finset.sum_div]
  have hΩ' : (Nat.card F : ℝ) * Ω.ncard ≤ ∑ j ∈ T, (Nat.card (C.parts j) : ℝ) := by
    exact_mod_cast hΩ
  have hG0 : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  rw [div_le_div_iff₀ hn0 hG0, ← hG]
  calc (Ω.ncard : ℝ) * (Nat.card F * F.index) = (Nat.card F * Ω.ncard) * F.index := by ring
    _ ≤ (∑ j ∈ T, (Nat.card (C.parts j) : ℝ)) * F.index := by gcongr
end Erdos274.SevenJoin
