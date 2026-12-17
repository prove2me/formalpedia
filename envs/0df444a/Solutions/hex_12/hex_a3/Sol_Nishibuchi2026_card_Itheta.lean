-- Prove2me | solution 1 for Nishibuchi2026.card_Itheta
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T23:15:18.060654+00:00
-- url     : https://prove2.me/submissions/0a026e2e-9670-4a71-84ba-5bb3414f44c4

import Definitions.hex_54.hex_5f.Def_Nishibuchi2026_Defs
set_option autoImplicit false

/-!
# Nishibuchi (2026), "Infinitude of non-Wall-Sun-Sun primes": proved items

arXiv:2612.24870. Proofs written independently for this formalization.
-/

set_option autoImplicit false

open Finset Polynomial intervalIntegral

namespace Nishibuchi2026

theorem card_Itheta_arch (θ : ℚ) (hθ1 : θ ≤ 1) (m : ℕ) (hint : ∃ z : ℕ, θ * m = z) :
    (Iθ θ m).card = m := by
  obtain ⟨z, hz⟩ := hint
  have hzm : z ≤ m := by
    have : (z : ℚ) ≤ m := by rw [← hz]; nlinarith [(Nat.cast_nonneg m : (0 : ℚ) ≤ m)]
    exact_mod_cast this
  have h1 : (Icc 1 m : Finset ℕ).filter (fun v : ℕ => (v : ℚ) ≤ θ * m) = Icc 1 z := by
    ext v
    simp only [mem_filter, mem_Icc, hz, Nat.cast_le]
    omega
  have h2 : (Icc 1 m : Finset ℕ).filter (fun v : ℕ => (v : ℚ) ≤ (1 - θ) * m) = Icc 1 (m - z) := by
    have : (1 - θ) * (m : ℚ) = ((m - z : ℕ) : ℚ) := by
      rw [Nat.cast_sub hzm, ← hz]; ring
    ext v
    simp only [mem_filter, mem_Icc, this, Nat.cast_le]
    omega
  unfold Iθ
  rw [h1, h2, card_union_of_disjoint]
  · rw [card_image_of_injOn, card_image_of_injective _ (fun x y h => by omega)]
    · simp only [Nat.card_Icc]; omega
    · intro x hx y hy h
      simp only [coe_Icc, Set.mem_Icc] at hx hy
      simp only at h
      omega
  · rw [disjoint_left]
    intro a ha hb
    simp only [mem_image, mem_Icc] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, hxy⟩ := hb
    omega

end Nishibuchi2026

open Finset

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Nishibuchi2026 in
theorem solution (θ : ℚ) (hθ1 : θ ≤ 1) (m : ℕ) (hint : ∃ z : ℕ, θ * m = z) :
    (Iθ θ m).card = m := by
  apply Nishibuchi2026.card_Itheta_arch <;> assumption
