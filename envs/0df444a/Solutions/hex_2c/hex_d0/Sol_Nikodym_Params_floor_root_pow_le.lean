-- Prove2me | solution 1 for Nikodym.Params.floor_root_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-28T17:40:38.600367+00:00
-- url     : https://prove2.me/submissions/30754647-849f-4583-864f-bc138b1ee67a

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem solution {k : ℕ} (hk : k ≠ 0) :
    ⌊(q : ℝ) ^ (k : ℝ)⁻¹⌋₊ ^ k ≤ q := by
  have hq : (0:ℝ) ≤ q := Nat.cast_nonneg q
  have h1 : (⌊(q : ℝ) ^ (k : ℝ)⁻¹⌋₊ : ℝ) ≤ (q : ℝ) ^ (k : ℝ)⁻¹ :=
    Nat.floor_le (Real.rpow_nonneg hq _)
  have h2 : ((⌊(q : ℝ) ^ (k : ℝ)⁻¹⌋₊ : ℝ)) ^ k ≤ ((q : ℝ) ^ (k : ℝ)⁻¹) ^ k :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h1 k
  rw [← Real.rpow_natCast ((q : ℝ) ^ (k : ℝ)⁻¹) k, ← Real.rpow_mul hq,
    inv_mul_cancel₀ (by exact_mod_cast hk), Real.rpow_one] at h2
  exact_mod_cast h2
