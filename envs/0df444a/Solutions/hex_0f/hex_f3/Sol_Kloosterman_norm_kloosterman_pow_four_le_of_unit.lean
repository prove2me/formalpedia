-- Prove2me | solution 1 for Kloosterman.norm_kloosterman_pow_four_le_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:20:51.342369+00:00
-- url     : https://prove2.me/submissions/d134f013-c0ca-48fe-bb8e-20e371b63dd7

import Mathlib
import Definitions.hex_d1.hex_96.Def_KL_Moments
import Theorems.hex_e1.hex_ff.Thm_Kloosterman_totient_mul_norm_pow_four_le
import Theorems.hex_e5.hex_3c.Thm_Kloosterman_fourCount_le

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]
variable {p : ℕ} [Fact p.Prime]
theorem solution (a : (ZMod p)ˣ) (b : ZMod p) :
    ‖kloosterman (a : ZMod p) b‖ ^ 4 ≤ 3 * (p : ℝ) ^ 3 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h := totient_mul_norm_pow_four_le a b
  rw [Nat.totient_prime Fact.out] at h
  have hN : (fourCount p : ℝ) ≤ 3 * ((p - 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast fourCount_le (p := p)
  have hp1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
  have hle : ((p - 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
  have hsq : ((p - 1 : ℕ) : ℝ) ^ 2 ≤ ((p - 1 : ℕ) : ℝ) * p := by nlinarith
  have h2 : ((p - 1 : ℕ) : ℝ) * ‖kloosterman (a : ZMod p) b‖ ^ 4 ≤
      ((p - 1 : ℕ) : ℝ) * (3 * (p : ℝ) ^ 3) := by
    calc _ ≤ (p : ℝ) ^ 2 * fourCount p := h
      _ ≤ (p : ℝ) ^ 2 * (3 * ((p - 1 : ℕ) : ℝ) ^ 2) := by gcongr
      _ ≤ (p : ℝ) ^ 2 * (3 * (((p - 1 : ℕ) : ℝ) * p)) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left h2 hp1
