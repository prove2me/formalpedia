-- Prove2me | solution 1 for LowRankShifts.MatPoly.section_2_5_eq_1
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T11:13:23.774447+00:00
-- url     : https://prove2.me/submissions/83424739-3183-4621-bb4d-94951a5cbc65

import Definitions.hex_74.hex_b7.Def_LowRankShifts_MatPoly_Fourier
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Tactic.Ring

open LowRankShifts.MatPoly

private theorem phase_eq {p : ℕ} [Fact p.Prime] (z : ZMod p) :
    omegaInvPow z = ZMod.stdAddChar (-z) := by
  have h := ZMod.stdAddChar_coe (N := p) (-(z.val : ℤ))
  rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val] at h
  rw [h]
  simp only [omegaInvPow, Int.cast_neg, Int.cast_natCast]
  congr 1
  ring

private theorem phase_add {p : ℕ} [Fact p.Prime] {n m : ℕ}
    (W A X : Matrix (Fin n) (Fin m) (ZMod p)) :
    omegaInvPow (frob W (A + X)) = omegaInvPow (frob W A) * omegaInvPow (frob W X) := by
  simp only [phase_eq, frob, Matrix.add_apply, mul_add, Finset.sum_add_distrib,
    neg_add, AddChar.map_add_eq_mul]

theorem solution {p : ℕ} [Fact p.Prime] {n m : ℕ}
    (D : PMF (Matrix (Fin n) (Fin m) (ZMod p))) (f : Matrix (Fin n) (Fin m) (ZMod p) → ℂ)
    (W : Matrix (Fin n) (Fin m) (ZMod p)) :
    fourier (fun A => ∑ X, ((D X).toReal : ℂ) * f (A - X)) W =
      fourier f W * fourier (fun X => ((D X).toReal : ℂ)) W := by
  classical
  let g := fun X => ((D X).toReal : ℂ)
  let χ := fun A => omegaInvPow (frob W A)
  change (∑ A, (∑ X, g X * f (A - X)) * χ A) = (∑ A, f A * χ A) * ∑ X, g X * χ X
  conv_rhs => rw [Finset.mul_sum]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (f := fun A X => g X * f (A - X) * χ A)]
  apply Finset.sum_congr rfl
  intro X _
  calc
    (∑ A, g X * f (A - X) * χ A) = ∑ B, g X * f (B + X - X) * χ (B + X) :=
      (Equiv.sum_comp (Equiv.addRight X) (fun A => g X * f (A - X) * χ A)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro B _
      simp only [add_sub_cancel_right, χ, phase_add]
      ring
