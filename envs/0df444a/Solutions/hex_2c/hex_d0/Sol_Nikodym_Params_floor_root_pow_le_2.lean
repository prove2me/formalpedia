-- Prove2me | solution 2 for Nikodym.Params.floor_root_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:17:45.966459+00:00
-- url     : https://prove2.me/submissions/27c7bada-c548-4ec3-973d-10915f917de6

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters

set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
namespace Nikodym.Params
theorem _root_.solution {k : ℕ} (hk : k ≠ 0) :
    ⌊(q : ℝ) ^ (k : ℝ)⁻¹⌋₊ ^ k ≤ q := by
  have hy : 0 ≤ (q : ℝ) ^ (k : ℝ)⁻¹ := rpow_nonneg (Nat.cast_nonneg _) _
  have hfl : (⌊(q : ℝ) ^ (k : ℝ)⁻¹⌋₊ : ℝ) ≤ (q : ℝ) ^ (k : ℝ)⁻¹ :=
    Nat.floor_le hy
  have hkpos : 0 < (k : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have hpow : (⌊(q : ℝ) ^ (k : ℝ)⁻¹⌋₊ : ℝ) ^ (k : ℝ) ≤
      ((q : ℝ) ^ (k : ℝ)⁻¹) ^ (k : ℝ) :=
    rpow_le_rpow (Nat.cast_nonneg _) hfl hkpos.le
  rw [rpow_inv_rpow (Nat.cast_nonneg q) (Nat.cast_ne_zero.2 hk)] at hpow
  exact mod_cast hpow
end Nikodym.Params
