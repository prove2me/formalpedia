-- Prove2me | solution 1 for Section4.RealForms.NonnegativityBound.coeff_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:19:40.031712+00:00
-- url     : https://prove2.me/submissions/61e37a7c-4856-413f-80b7-4567017b1f56

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound

set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.NonnegativityBound
namespace Section4.RealForms.NonnegativityBound
theorem _root_.solution {k : ℤ} (r : ℝ) (f : RealModularForm k) (n : ℕ) :
    RealModularForm.coeff (r • f) n = r * RealModularForm.coeff f n := by
  change RealModularForm.coeffLinear n (r • f) = _
  rw [map_smul]
  rfl
end Section4.RealForms.NonnegativityBound
