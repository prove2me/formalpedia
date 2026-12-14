-- Prove2me | solution 1 for MatDiffQ.eq_C17
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:42:19.689105+00:00
-- url     : https://prove2.me/submissions/c9ce2c56-65e4-45fc-b6b9-e4272402bf6b

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic

open scoped Matrix ComplexOrder
open MatDiffQ

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (A Γ C : Matrix ι ι ℂ) (β : ℝ)
    (hA : A.IsHermitian) (hΓ : Γ.PosSemidef) :
    (-(Complex.I • A) - Γ)ᴴ * (1 + expT β A)⁻¹ + (1 + expT β A)⁻¹ * (-(Complex.I • A) - Γ) + C = 0 ↔
      C = (1 + expT β A)⁻¹ * Γ + Γ * (1 + expT β A)⁻¹ := by
  have hE : Commute A (1 + expT β A) :=
    (Commute.one_right A).add_right ((Commute.refl A).smul_right (β : ℂ)).exp_right
  set X := (1 + expT β A)⁻¹
  have hX : Commute A X := by
    rw [show X = (1 + expT β A)⁻¹ from rfl, Matrix.nonsing_inv_eq_ringInverse]
    by_cases hu : IsUnit (1 + expT β A)
    · obtain ⟨u, hu⟩ := hu
      rw [← hu] at hE ⊢
      rw [Ring.inverse_unit]
      exact hE.units_inv_right
    · rw [Ring.inverse_non_unit _ hu]
      exact Commute.zero_right A
  have h : (-(Complex.I • A) - Γ)ᴴ * X + X * (-(Complex.I • A) - Γ) + C =
      C - (X * Γ + Γ * X) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_neg, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_I, hA.eq, hΓ.isHermitian.eq, neg_smul, neg_neg,
      sub_mul, mul_sub, mul_neg, (hX.smul_left Complex.I).eq]
    abel
  rw [h, sub_eq_zero]
