-- Prove2me | solution 1 for TwoAdicNegacyclicSubPyramidCore.thm2_orbit_sign_and_2adic_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:57:44.547456+00:00
-- url     : https://prove2.me/submissions/50d541a8-396c-477d-99f7-a4f0c5967047

import Definitions.hex_ae.hex_4c.Def_TwoAdicNegacyclicSubPyramidCore_8D4T6V
import Theorems.hex_51.hex_19.Thm_TwoAdicNegacyclicSubPyramidCore_closingFactor_two_iff_odd
import Theorems.hex_d8.hex_6c.Thm_TwoAdicNegacyclicSubPyramidCore_closingFactor_zero_iff_even

open TwoAdicNegacyclicSubPyramidCore

theorem solution (k q : Nat) :
    let h := k - 1
    let g := Nat.gcd (q + 1) h
    let m := (q + 1) / g
    let d := h / g
    (m * g = q + 1 ∧ d * g = h ∧ m * h = (q + 1) * d) ∧
    (k % 2 = 0 → closingFactor (m * k) = 0 ∧ couplingResidue (m * k) = 0) ∧
    (k % 2 = 1 →
      (closingFactor (m * k) = 0 ↔ m % 2 = 0) ∧
      (closingFactor (m * k) = 2 ↔ m % 2 = 1) ∧
      (m % 2 = 0 → 2 * ((m / 2) * g) = q + 1)) := by
  intro h g m d
  have hg_dvd_q : g ∣ (q + 1) := Nat.gcd_dvd_left (q + 1) h
  have hg_dvd_h : g ∣ h := Nat.gcd_dvd_right (q + 1) h
  have hmg : m * g = q + 1 := by
    dsimp only [m]
    rw [Nat.mul_comm]
    exact Nat.mul_div_cancel' hg_dvd_q
  have hdg : d * g = h := by
    dsimp only [d]
    rw [Nat.mul_comm]
    exact Nat.mul_div_cancel' hg_dvd_h
  have hmh : m * h = (q + 1) * d := by
    calc
      m * h = m * (d * g) := by rw [hdg]
      _ = (m * g) * d := by rw [Nat.mul_comm d g, ← Nat.mul_assoc]
      _ = (q + 1) * d := by rw [hmg]
  refine ⟨⟨hmg, hdg, hmh⟩, ?_, ?_⟩
  · intro hkeven
    have hmk_even : (m * k) % 2 = 0 := by
      rw [Nat.mul_mod, hkeven, Nat.mul_zero, Nat.zero_mod]
    refine ⟨(closingFactor_zero_iff_even (m * k)).2 hmk_even, ?_⟩
    unfold couplingResidue
    rw [hmk_even]
  · intro hkodd
    have hmk_mod : (m * k) % 2 = m % 2 := by
      rw [Nat.mul_mod, hkodd, Nat.mul_one, Nat.mod_mod]
    refine ⟨?_, ?_, ?_⟩
    · rw [closingFactor_zero_iff_even, hmk_mod]
    · rw [closingFactor_two_iff_odd, hmk_mod]
    · intro hmeven
      have hm2 : 2 * (m / 2) = m := by omega
      calc
        2 * ((m / 2) * g) = (2 * (m / 2)) * g := by rw [Nat.mul_assoc]
        _ = m * g := by rw [hm2]
        _ = q + 1 := hmg
