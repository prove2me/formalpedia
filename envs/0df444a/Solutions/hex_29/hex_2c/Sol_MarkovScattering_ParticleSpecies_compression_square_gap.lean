-- Prove2me | solution 1 for MarkovScattering.ParticleSpecies.compression_square_gap
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:20:57.380128+00:00
-- url     : https://prove2.me/submissions/8211b0e8-06ed-4ef8-8576-96ca7c586d64

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Hermitian
open Matrix
open scoped Matrix ComplexOrder

variable {X V : Type*} [Fintype X] [Fintype V] [DecidableEq X] [DecidableEq V]

theorem solution (E : Matrix X V ℂ) (T : Matrix X X ℂ)
    (hE : Eᴴ * E = 1) (hT : T.IsHermitian) :
    let leakage := (1 - E * Eᴴ) * T * E
    Eᴴ * (T * T) * E - (Eᴴ * T * E) * (Eᴴ * T * E) = leakageᴴ * leakage := by
  let Q : Matrix X X ℂ := 1 - E * Eᴴ
  have hQ : Qᴴ = Q := by
    simp only [Q, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hQ2 : Q * Q = Q := by
    have hP : (E * Eᴴ) * (E * Eᴴ) = E * Eᴴ := by
      calc
        _ = (E * (Eᴴ * E)) * Eᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hE, Matrix.mul_one]
    dsimp only [Q]
    rw [sub_mul, one_mul, mul_sub, mul_one, hP, sub_self, sub_zero]
  change _ = (Q * T * E)ᴴ * (Q * T * E)
  calc
    _ = Eᴴ * T * Q * T * E := by
      dsimp only [Q]
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
    _ = (Q * T * E)ᴴ * (Q * T * E) := by
      simp only [Matrix.conjTranspose_mul, hQ, hT.eq]
      calc
        _ = Eᴴ * (T * (Q*Q) * T) * E := by rw [hQ2]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
