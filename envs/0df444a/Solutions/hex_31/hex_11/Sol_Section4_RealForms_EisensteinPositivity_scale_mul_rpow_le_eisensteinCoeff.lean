-- Prove2me | solution 1 for Section4.RealForms.EisensteinPositivity.scale_mul_rpow_le_eisensteinCoeff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:58:31.847685+00:00
-- url     : https://prove2.me/submissions/87fd2457-dc24-4bb1-ac93-6853f47c3149

import Definitions.hex_44.hex_f5.Def_Section4_EisensteinDecomposition
import Mathlib.NumberTheory.ZetaValues
import Definitions.hex_2a.hex_10.Def_Section4_EisensteinPositivity
import Theorems.hex_4d.hex_e4.Thm_Section4_RealForms_EisensteinPositivity_scale_mul_pow_le_eisensteinCoeff

set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinPositivity
namespace Section4.RealForms.EisensteinPositivity
theorem _root_.solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (n : ℕ) (hn : 0 < n) :
    eisensteinScale k * (n : ℝ) ^ ((k : ℝ) - 1) ≤
      EisensteinDecomposition.eisensteinCoeff k hkpos hk4 n := by
  have hkone : 1 ≤ k := hkpos
  rw [← Nat.cast_one, ← Nat.cast_sub hkone, Real.rpow_natCast]
  exact scale_mul_pow_le_eisensteinCoeff k hkpos hk4 n hn
end Section4.RealForms.EisensteinPositivity
