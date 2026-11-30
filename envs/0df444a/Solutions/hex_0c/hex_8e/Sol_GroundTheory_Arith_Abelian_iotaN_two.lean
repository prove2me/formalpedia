-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.iotaN_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:33:15.027711+00:00
-- url     : https://prove2.me/submissions/831981ac-c169-46d4-9db1-8663ec2d126b

import Mathlib
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
import Definitions.hex_0f.hex_ce.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplitVal
import Theorems.hex_6e.hex_a6.Thm_GroundTheory_Arith_Abelian_top_ne_three_mul
import Theorems.hex_ac.hex_56.Thm_GroundTheory_Arith_Abelian_iotaN_of_le
import Theorems.hex_ec.hex_08.Thm_GroundTheory_Arith_Abelian_iotaN_of_lt
import Theorems.hex_6e.hex_8a.Thm_GroundTheory_Arith_Abelian_iotaN_swap
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsDiscreteValuationRing
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {n : ℕ} {τ aP bP aR bR : ℕ∞} (hτ : 1 ≤ τ)
    (cP : (aP = bP ∧ 2 * aP = n) ∨ (aP ≠ bP ∧ min aP bP = τ))
    (cR : (aR = bR ∧ 2 * aR = n) ∨ (aR ≠ bR ∧ min aR bR = τ))
    (sP : aP ≠ bP → (3 * τ < n → aP + bP = 3 * τ) ∧ (n < 3 * τ → aP + bP = n))
    (sR : aR ≠ bR → (3 * τ < n → aR + bR = 3 * τ) ∧ (n < 3 * τ → aR + bR = n))
    (hα : (3 * τ < n → aP + aR = 3 * τ) ∧ (n < 3 * τ → aP + aR = n) ∧ (3 * τ = n → n ≤ aP + aR))
    (hβ : (3 * τ < n → bP + bR = 3 * τ) ∧ (n < 3 * τ → bP + bR = n) ∧ (3 * τ = n → n ≤ bP + bR)) :
    iotaN n aP bP + iotaN n aR bR = 0 := by
  have fin_of_two : ∀ {a : ℕ∞}, 2 * a = (n : ℕ∞) → a ≠ ⊤ := by
    intro a h; rintro rfl; simp at h
  have min_cases : ∀ {a b : ℕ∞}, a ≠ b → min a b = τ → (a = τ ∧ τ < b) ∨ (b = τ ∧ τ < a) := by
    intro a b hab hm
    rcases le_total a b with h | h
    · rw [min_eq_left h] at hm; exact Or.inl ⟨hm, hm ▸ lt_of_le_of_ne h hab⟩
    · rw [min_eq_right h] at hm; exact Or.inr ⟨hm, hm ▸ lt_of_le_of_ne h (Ne.symm hab)⟩
  have hτ' : ∀ {a b : ℕ∞}, a ≠ b → min a b = τ → τ ≠ ⊤ := by
    intro a b hab hm hτt
    rw [hτt, min_eq_top] at hm
    exact hab (hm.1.trans hm.2.symm)
  rcases cP with ⟨tP, hP⟩ | ⟨nP, mP⟩ <;> rcases cR with ⟨tR, hR⟩ | ⟨nR, mR⟩
  · subst tP tR
    rw [iotaN_of_le le_rfl, iotaN_of_le le_rfl]
    lift aP to ℕ using fin_of_two hP
    lift aR to ℕ using fin_of_two hR
    simp only [ENat.toNat_natCast]
    have h1 : 2 * aP = n := by exact_mod_cast hP
    have h2 : 2 * aR = n := by exact_mod_cast hR
    rw [← Nat.cast_add, show aP + aR = n by omega, ZMod.natCast_self]
  · exfalso
    subst tP
    have hτf := hτ' nR mR
    lift τ to ℕ using hτf
    lift aP to ℕ using fin_of_two hP
    have h1 : 2 * aP = n := by exact_mod_cast hP
    have hτ1 : 1 ≤ τ := by exact_mod_cast hτ
    rcases lt_trichotomy (3 * τ) n with h | h | h
    · have e1 := hα.1 (by exact_mod_cast h)
      have e2 := hβ.1 (by exact_mod_cast h)
      have haR : aR ≠ ⊤ := by rintro rfl; simp at e1; exact absurd e1 (top_ne_three_mul τ)
      have hbR : bR ≠ ⊤ := by rintro rfl; simp at e2; exact absurd e2 (top_ne_three_mul τ)
      lift aR to ℕ using haR
      lift bR to ℕ using hbR
      apply nR
      have e1' : aP + aR = 3 * τ := by exact_mod_cast e1
      have e2' : aP + bR = 3 * τ := by exact_mod_cast e2
      exact_mod_cast (show aR = bR by omega)
    · have e1 := hα.2.2 (by exact_mod_cast h)
      have e2 := hβ.2.2 (by exact_mod_cast h)
      rcases min_cases nR mR with ⟨hm, -⟩ | ⟨hm, -⟩
      · rw [hm] at e1
        have : n ≤ aP + τ := by exact_mod_cast e1
        omega
      · rw [hm] at e2
        have : n ≤ aP + τ := by exact_mod_cast e2
        omega
    · have e1 := hα.2.1 (by exact_mod_cast h)
      have e2 := hβ.2.1 (by exact_mod_cast h)
      have haR : aR ≠ ⊤ := by rintro rfl; simp at e1
      have hbR : bR ≠ ⊤ := by rintro rfl; simp at e2
      lift aR to ℕ using haR
      lift bR to ℕ using hbR
      apply nR
      have e1' : aP + aR = n := by exact_mod_cast e1
      have e2' : aP + bR = n := by exact_mod_cast e2
      exact_mod_cast (show aR = bR by omega)
  · exfalso
    subst tR
    have hτf := hτ' nP mP
    lift τ to ℕ using hτf
    lift aR to ℕ using fin_of_two hR
    have h1 : 2 * aR = n := by exact_mod_cast hR
    have hτ1 : 1 ≤ τ := by exact_mod_cast hτ
    rcases lt_trichotomy (3 * τ) n with h | h | h
    · have e1 := hα.1 (by exact_mod_cast h)
      have e2 := hβ.1 (by exact_mod_cast h)
      have haP : aP ≠ ⊤ := by rintro rfl; simp at e1; exact absurd e1 (top_ne_three_mul τ)
      have hbP : bP ≠ ⊤ := by rintro rfl; simp at e2; exact absurd e2 (top_ne_three_mul τ)
      lift aP to ℕ using haP
      lift bP to ℕ using hbP
      apply nP
      have e1' : aP + aR = 3 * τ := by exact_mod_cast e1
      have e2' : bP + aR = 3 * τ := by exact_mod_cast e2
      exact_mod_cast (show aP = bP by omega)
    · have e1 := hα.2.2 (by exact_mod_cast h)
      have e2 := hβ.2.2 (by exact_mod_cast h)
      rcases min_cases nP mP with ⟨hm, -⟩ | ⟨hm, -⟩
      · rw [hm] at e1
        have : n ≤ τ + aR := by exact_mod_cast e1
        omega
      · rw [hm] at e2
        have : n ≤ τ + aR := by exact_mod_cast e2
        omega
    · have e1 := hα.2.1 (by exact_mod_cast h)
      have e2 := hβ.2.1 (by exact_mod_cast h)
      have haP : aP ≠ ⊤ := by rintro rfl; simp at e1
      have hbP : bP ≠ ⊤ := by rintro rfl; simp at e2
      lift aP to ℕ using haP
      lift bP to ℕ using hbP
      apply nP
      have e1' : aP + aR = n := by exact_mod_cast e1
      have e2' : bP + aR = n := by exact_mod_cast e2
      exact_mod_cast (show aP = bP by omega)
  · have hτf := hτ' nP mP
    lift τ to ℕ using hτf
    have hτ1 : 1 ≤ τ := by exact_mod_cast hτ
    rcases lt_trichotomy (3 * τ) n with h | h | h
    · have e1 := hα.1 (by exact_mod_cast h)
      have e2 := hβ.1 (by exact_mod_cast h)
      have e3 := (sP nP).1 (by exact_mod_cast h)
      have e4 := (sR nR).1 (by exact_mod_cast h)
      have haP : aP ≠ ⊤ := by rintro rfl; simp at e1; exact absurd e1 (top_ne_three_mul τ)
      have hbP : bP ≠ ⊤ := by rintro rfl; simp at e2; exact absurd e2 (top_ne_three_mul τ)
      have haR : aR ≠ ⊤ := by rintro rfl; simp at e1; exact absurd e1 (top_ne_three_mul τ)
      have hbR : bR ≠ ⊤ := by rintro rfl; simp at e2; exact absurd e2 (top_ne_three_mul τ)
      lift aP to ℕ using haP
      lift bP to ℕ using hbP
      lift aR to ℕ using haR
      lift bR to ℕ using hbR
      have e1' : aP + aR = 3 * τ := by exact_mod_cast e1
      have e3' : aP + bP = 3 * τ := by exact_mod_cast e3
      have e4' : aR + bR = 3 * τ := by exact_mod_cast e4
      rw [show aR = bP by omega, show bR = aP by omega,
        iotaN_swap (fun h => absurd h nP), add_neg_cancel]
    · rcases min_cases nP mP with ⟨hmP, hlP⟩ | ⟨hmP, hlP⟩ <;>
        rcases min_cases nR mR with ⟨hmR, hlR⟩ | ⟨hmR, hlR⟩
      · have e1 := hα.2.2 (by exact_mod_cast h)
        rw [hmP, hmR] at e1
        have : n ≤ τ + τ := by exact_mod_cast e1
        omega
      · rw [iotaN_of_lt (hmP ▸ hlP), iotaN_of_le (hmR ▸ hlR).le, hmP, hmR, neg_add_cancel]
      · rw [iotaN_of_le (hmP ▸ hlP).le, iotaN_of_lt (hmR ▸ hlR), hmP, hmR, add_neg_cancel]
      · have e2 := hβ.2.2 (by exact_mod_cast h)
        rw [hmP, hmR] at e2
        have : n ≤ τ + τ := by exact_mod_cast e2
        omega
    · have e1 := hα.2.1 (by exact_mod_cast h)
      have e2 := hβ.2.1 (by exact_mod_cast h)
      have e3 := (sP nP).2 (by exact_mod_cast h)
      have e4 := (sR nR).2 (by exact_mod_cast h)
      have haP : aP ≠ ⊤ := by rintro rfl; simp at e1
      have hbP : bP ≠ ⊤ := by rintro rfl; simp at e2
      have haR : aR ≠ ⊤ := by rintro rfl; simp at e1
      have hbR : bR ≠ ⊤ := by rintro rfl; simp at e2
      lift aP to ℕ using haP
      lift bP to ℕ using hbP
      lift aR to ℕ using haR
      lift bR to ℕ using hbR
      have e1' : aP + aR = n := by exact_mod_cast e1
      have e3' : aP + bP = n := by exact_mod_cast e3
      have e4' : aR + bR = n := by exact_mod_cast e4
      rw [show aR = bP by omega, show bR = aP by omega,
        iotaN_swap (fun h => absurd h nP), add_neg_cancel]
end GroundTheory.Arith.Abelian
