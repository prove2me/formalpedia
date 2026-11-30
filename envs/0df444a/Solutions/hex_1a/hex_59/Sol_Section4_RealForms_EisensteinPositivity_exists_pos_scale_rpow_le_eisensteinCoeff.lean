-- Prove2me | solution 1 for Section4.RealForms.EisensteinPositivity.exists_pos_scale_rpow_le_eisensteinCoeff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:01:28.530806+00:00
-- url     : https://prove2.me/submissions/7343ca5b-dee9-4a52-9c57-8116eaf2715b

import Definitions.hex_44.hex_f5.Def_Section4_EisensteinDecomposition
import Mathlib.NumberTheory.ZetaValues
import Definitions.hex_2a.hex_10.Def_Section4_EisensteinPositivity
import Theorems.hex_53.hex_1d.Thm_Section4_RealForms_EisensteinPositivity_eisensteinScale_pos
import Theorems.hex_31.hex_11.Thm_Section4_RealForms_EisensteinPositivity_scale_mul_rpow_le_eisensteinCoeff

set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinPositivity
namespace Section4.RealForms.EisensteinPositivity
theorem _root_.solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
      c * (n : ℝ) ^ ((k : ℝ) - 1) ≤
        EisensteinDecomposition.eisensteinCoeff k hkpos hk4 n := by
  exact ⟨eisensteinScale k, eisensteinScale_pos k hkpos hk4,
    scale_mul_rpow_le_eisensteinCoeff k hkpos hk4⟩
end Section4.RealForms.EisensteinPositivity
