-- Prove2me | solution 1 for GlobalTheory.FrameLog.transvection_factor
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T18:02:39.27028+00:00
-- url     : https://prove2.me/submissions/4906dfaf-eb2b-4626-b1e1-4095ee0cf717

import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Matrix

theorem solution {N : ℕ} {i j : Fin N} (hij : i ≠ j) {t : ℂ} (ht : t ≠ 0) :
    transvection i j t * transvection j i (-t⁻¹) *
        (1 + single j j (t⁻¹ - 1) + single i i (t - 1)) =
      transvection j i (-1 : ℂ) * transvection i j 1 *
        transvection j i (-1) * transvection i j (-t⁻¹) := by
  have hji := hij.symm
  simp only [transvection, mul_add, add_mul, Matrix.mul_one, Matrix.one_mul,
    single_mul_single_same, single_mul_single_of_ne _ _ _ _ hij,
    single_mul_single_of_ne _ _ _ _ hji, Matrix.zero_mul, add_zero]
  ext a c
  simp only [Matrix.add_apply, single_apply]
  split_ifs <;> simp_all <;> field_simp <;> ring
