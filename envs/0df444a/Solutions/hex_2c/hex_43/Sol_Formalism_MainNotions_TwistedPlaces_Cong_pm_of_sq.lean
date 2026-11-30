-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.Cong.pm_of_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:20:23.877696+00:00
-- url     : https://prove2.me/submissions/09ddffae-cae5-4a98-a3ee-26bf378cc974

import Mathlib
import Definitions.hex_bb.hex_a0.Def_Development_AutomorphicArithmetic_ResidueCharacters_SumLogDivSqModPmOneLe
import Theorems.hex_61.hex_33.Thm_Formalism_MainNotions_TwistedPlaces_Cong_coprime_two_pow_of_odd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces Formalism.MainNotions.TwistedPlaces.Cong
namespace Formalism.MainNotions.TwistedPlaces.Cong
theorem _root_.solution (K : ℕ) (y : ℤ) (hy : Odd y)
    (h : (2:ℤ) ^ K ∣ y ^ 2 - 1 ∨ (2:ℤ) ^ K ∣ y ^ 2 + 1) :
    (2:ℤ) ^ (K - 1) ∣ y - 1 ∨ (2:ℤ) ^ (K - 1) ∣ y + 1 := by
  obtain ⟨b, rfl⟩ := hy
  rcases K with _ | _ | k
  · simp
  · simp
  simp only [Nat.add_sub_cancel]
  have e4 : (2:ℤ) ^ (k + 1 + 1) = 4 * 2 ^ k := by ring
  rw [e4] at h
  rcases h with h | h
  · have e : (2 * b + 1) ^ 2 - 1 = 4 * (b * (b + 1)) := by ring
    rw [e] at h
    have h' := (mul_dvd_mul_iff_left (by norm_num : (4:ℤ) ≠ 0)).mp h
    rcases Int.even_or_odd b with hb | hb
    · left
      have hb1 : Odd (b + 1) := hb.add_one
      have : (2:ℤ) ^ k ∣ b := (coprime_two_pow_of_odd k _ hb1).dvd_of_dvd_mul_right h'
      have e2 : 2 * b + 1 - 1 = 2 * b := by ring
      rw [e2, pow_succ, mul_comm _ (2:ℤ)]
      exact mul_dvd_mul_left 2 this
    · right
      have : (2:ℤ) ^ k ∣ b + 1 := (coprime_two_pow_of_odd k _ hb).dvd_of_dvd_mul_left h'
      have e2 : 2 * b + 1 + 1 = 2 * (b + 1) := by ring
      rw [e2, pow_succ, mul_comm _ (2:ℤ)]
      exact mul_dvd_mul_left 2 this
  · exfalso
    have e : (2 * b + 1) ^ 2 + 1 = 4 * (b * (b + 1)) + 2 := by ring
    rw [e] at h
    have h4 : (4:ℤ) ∣ 4 * (b * (b + 1)) + 2 := dvd_trans ⟨2 ^ k, rfl⟩ h
    generalize b * (b + 1) = t at h4
    omega
end Formalism.MainNotions.TwistedPlaces.Cong
