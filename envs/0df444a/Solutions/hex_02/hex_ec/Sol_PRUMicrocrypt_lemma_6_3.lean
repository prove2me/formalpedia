-- Prove2me | solution 1 for PRUMicrocrypt.lemma_6_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T00:44:07.61698+00:00
-- url     : https://prove2.me/submissions/c2cb5ccf-e91c-4537-ba9c-847a2e79a477

import Mathlib
import Definitions.hex_b5.hex_80.Def_PRUMicrocrypt_sensitivity

set_option autoImplicit false

namespace PRUMicrocrypt
namespace L63

lemma part1 (m : ℕ) (hm : 1 ≤ m) (f : (Fin m → Bool) → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (δ : ℝ) (hδ0 : 0 < δ) (x : Fin m → Bool) :
    avgChange f x ≤ δ + (sensitivity δ f x : ℝ) / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hterm : ∀ i : Fin m, |f x - f (flipBit x i)| ≤
      δ + (if δ ≤ |f x - f (flipBit x i)| then (1 : ℝ) else 0) := by
    intro i
    have h1 := hf x; have h2 := hf (flipBit x i)
    have hab : |f x - f (flipBit x i)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    split_ifs with h
    · linarith
    · rw [not_le] at h; linarith
  have hsum : ∑ i : Fin m, |f x - f (flipBit x i)| ≤ m * δ + (sensitivity δ f x : ℝ) := by
    calc ∑ i : Fin m, |f x - f (flipBit x i)|
        ≤ ∑ i : Fin m, (δ + (if δ ≤ |f x - f (flipBit x i)| then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum (fun i _ => hterm i)
      _ = m * δ + (sensitivity δ f x : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Finset.sum_boole]
          rfl
  unfold avgChange
  rw [one_div, div_eq_mul_inv]
  have : (m : ℝ)⁻¹ * ∑ i : Fin m, |f x - f (flipBit x i)| ≤ (m : ℝ)⁻¹ * (m * δ + sensitivity δ f x) :=
    mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hm'.le)
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hm'.ne', one_mul] at this
  linarith [mul_comm ((sensitivity δ f x : ℝ)) ((m : ℝ)⁻¹)]

lemma unifProb_mono {α : Type*} [Fintype α] (E F : α → Prop) (h : ∀ x, E x → F x) :
    unifProb E ≤ unifProb F := by
  classical
  unfold unifProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact h x hx)

end L63
end PRUMicrocrypt

open PRUMicrocrypt in
theorem solution (m : ℕ) (hm : 1 ≤ m) (f : (Fin m → Bool) → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (∀ x, avgChange f x ≤ δ + (sensitivity δ f x : ℝ) / m) ∧
    ∀ t : ℝ, 0 ≤ t →
      unifProb (fun X : Fin m → Bool => δ + t / m < avgChange f X) ≤
        unifProb (fun X : Fin m → Bool => t ≤ (sensitivity δ f X : ℝ)) := by
  have _ := hδ1
  refine ⟨fun x => L63.part1 m hm f hf δ hδ0 x, fun t _ => ?_⟩
  apply L63.unifProb_mono
  intro X hX
  have h1 := L63.part1 m hm f hf δ hδ0 X
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have : t / m < (sensitivity δ f X : ℝ) / m := by linarith
  exact le_of_lt ((div_lt_div_iff_of_pos_right hm').1 this)
