-- Prove2me | solution 1 for Ilic2026.hypothesis_forces_order
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T23:57:47.103891+00:00
-- url     : https://prove2.me/submissions/ebfa3d36-0aec-4e3b-9ba6-c6650a30c6bb

import Definitions.hex_f8.hex_57.Def_Ilic2026_Defs
import Mathlib

set_option autoImplicit false

open SimpleGraph

namespace Ilic2026

theorem hypothesis_forces_order_proof (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (h : 1 / Real.sqrt s + 1 / Real.sqrt k ≤ 1 / 12) : 576 ^ 2 ≤ s * k := by
  set a : ℝ := 1 / Real.sqrt s with ha_def
  set b : ℝ := 1 / Real.sqrt k with hb_def
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hab_le : (a + b) ^ 2 ≤ (1/12 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (add_pos ha hb).le h 2
  have hab_prod : a * b ≤ 1 / 576 := by nlinarith [sq_nonneg (a - b), hab_le]
  have hprod_eq : a * b = 1 / Real.sqrt ((s * k : ℕ) : ℝ) := by
    rw [ha_def, hb_def, one_div_mul_one_div]
    congr 1
    rw [Nat.cast_mul, Real.sqrt_mul hsR.le]
  rw [hprod_eq] at hab_prod
  have hXpos : 0 < Real.sqrt ((s * k : ℕ) : ℝ) := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast Nat.mul_pos hs hk
  have h576 : (576:ℝ) ≤ Real.sqrt ((s * k : ℕ) : ℝ) := by
    have h1 : (Real.sqrt ((s * k : ℕ) : ℝ))⁻¹ ≤ (576:ℝ)⁻¹ := by
      simpa [one_div] using hab_prod
    exact (inv_le_inv₀ hXpos (by norm_num)).mp h1
  have hsq : (576:ℝ) ^ 2 ≤ ((s * k : ℕ) : ℝ) := by
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 576) h576 2
    rwa [Real.sq_sqrt (by positivity : (0:ℝ) ≤ ((s * k : ℕ) : ℝ))] at h2
  have hcast : ((576 ^ 2 : ℕ) : ℝ) ≤ ((s * k : ℕ) : ℝ) := by
    push_cast
    norm_num at hsq ⊢
    exact hsq
  exact_mod_cast hcast

end Ilic2026

theorem solution (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (h : 1 / Real.sqrt s + 1 / Real.sqrt k ≤ 1 / 12) : 576 ^ 2 ≤ s * k :=
  Ilic2026.hypothesis_forces_order_proof s k hs hk h

