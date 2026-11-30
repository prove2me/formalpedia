-- Prove2me | solution 1 for Section4.RealForms.NonnegativityBound.A_isGreatest_firstNegativeIndices_of_twelve_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:17:14.556296+00:00
-- url     : https://prove2.me/submissions/a0002200-06ed-4247-9918-eb0ddb34b21a

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound
import Theorems.hex_a7.hex_c1.Thm_Section4_RealForms_NonnegativityBound_hasNegativeNormalizedForm_of_twelve_le
import Theorems.hex_f6.hex_7e.Thm_Section4_RealForms_NonnegativityBound_A_isGreatest_firstNegativeIndices

set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.NonnegativityBound
namespace Section4.RealForms.NonnegativityBound
theorem _root_.solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (hk12 : 12 ≤ k) :
    IsGreatest (firstNegativeIndices k) (A k) :=
  A_isGreatest_firstNegativeIndices k hkpos hk4
    (hasNegativeNormalizedForm_of_twelve_le k hkpos hk4 hk12)
end Section4.RealForms.NonnegativityBound
