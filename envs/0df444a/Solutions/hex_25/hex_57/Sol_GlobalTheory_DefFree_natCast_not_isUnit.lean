-- Prove2me | solution 1 for GlobalTheory.DefFree.natCast_not_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T06:28:42.01325+00:00
-- url     : https://prove2.me/submissions/67a5771b-465c-4957-8043-f3d24491e3c2

import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

open NumberField

set_option autoImplicit false

theorem solution {K : Type} [Field K] [NumberField K] {g : ℕ} (hg : g.Prime) : ¬ IsUnit (g : 𝓞 K) := by
  intro hu
  have hn : IsUnit (Algebra.norm ℤ (g : 𝓞 K)) := hu.map (Algebra.norm ℤ)
  rw [Algebra.norm_natCast] at hn
  have hr : 0 < Module.finrank ℤ (𝓞 K) := (Module.finrank_pos_iff_of_free ℤ (𝓞 K)).mpr inferInstance
  exact hg.ne_one (Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp ((isUnit_pow_iff hr.ne').mp hn)))
