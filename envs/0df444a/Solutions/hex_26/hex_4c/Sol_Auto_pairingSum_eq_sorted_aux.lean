-- Prove2me | solution 1 for Auto.pairingSum_eq_sorted_aux
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:13:53.489702+00:00
-- url     : https://prove2.me/submissions/37b523bd-88e3-4060-83d1-97cfdfe66fe3

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_8a.hex_bc.Thm_P2M_Auto_pairingSum_swap___8ccf8e444902
public import Theorems.hex_6b.hex_94.Thm_P2M_Auto_pairingSum_swap___19c4c7703b5f

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
namespace Auto
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) {i j k l : Fin N}
    (hij : i < j) (hkl : k < l) (hik : i < k) (hjk : j ≠ k) (hjl : j ≠ l) :
    ∃ a b c d : Fin N, a < b ∧ b < c ∧ c < d ∧
      ∀ x : α, pairingSum f i j k l x = pairingSum f a b c d x := by
  rcases lt_trichotomy j k with h | h | h
  · exact ⟨i, j, k, l, hij, h, hkl, fun _ ↦ rfl⟩
  · exact absurd h hjk
  · rcases lt_trichotomy j l with h2 | h2 | h2
    · exact ⟨i, k, j, l, hik, h, h2, fun x ↦ pairingSum_swap₂₃ f i j k l x⟩
    · exact absurd h2 hjl
    · exact ⟨i, k, l, j, hik, hkl, h2, fun x ↦ by
        rw [pairingSum_swap₂₃ f i j k l x, pairingSum_swap₃₄ f i k j l x]⟩
end Auto
