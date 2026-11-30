-- Prove2me | solution 1 for PseudoRiemannian.all_plus_positive_definite
-- status  : ACCEPTED   (prove)
-- author  : @세리나
-- created : 2026-11-28T06:14:36.072883+00:00
-- url     : https://prove2.me/submissions/e3880e6c-4649-4bbe-bbc6-522ae9f1902a

import Mathlib
import Definitions.hex_2b.hex_8f.Def_PseudoRiemannian

open PseudoRiemannian Matrix
open scoped ContDiff

set_option autoImplicit false

theorem solution {n : ℕ} {g : Spc n → Matrix (Fin n) (Fin n) ℝ}
    {x : Spc n} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det)
    (hcong : Bᵀ * g x * B = (1 : Matrix (Fin n) (Fin n) ℝ)) (u : Spc n) :
    0 ≤ pair g x u u ∧ (pair g x u u = 0 → u = 0) := by
  have hunit : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr hB
  obtain ⟨v, hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hunit u
  have hpair (a b : Spc n) : pair g x a b = a ⬝ᵥ ((g x) *ᵥ b) := by
    simp only [pair, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  have hEq : pair g x u u = v ⬝ᵥ v := by
    calc
      pair g x u u = (B *ᵥ v) ⬝ᵥ ((g x) *ᵥ (B *ᵥ v)) := by
        rw [hpair, ← hv]
      _ = v ⬝ᵥ (Bᵀ *ᵥ ((g x) *ᵥ (B *ᵥ v))) := by
        rw [Matrix.dotProduct_mulVec v Bᵀ ((g x) *ᵥ (B *ᵥ v)), Matrix.vecMul_transpose]
      _ = v ⬝ᵥ ((Bᵀ * g x * B) *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = v ⬝ᵥ v := by rw [hcong, Matrix.one_mulVec]
  rw [hEq]
  constructor
  · exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
  · intro hz
    have hv0 := dotProduct_self_eq_zero.mp hz
    rw [← hv, hv0, Matrix.mulVec_zero]
