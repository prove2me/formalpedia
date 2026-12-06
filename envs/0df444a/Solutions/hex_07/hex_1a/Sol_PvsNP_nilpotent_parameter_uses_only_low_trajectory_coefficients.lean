-- Prove2me | solution 1 for PvsNP.nilpotent_parameter_uses_only_low_trajectory_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T20:48:38.603991+00:00
-- url     : https://prove2.me/submissions/fd42bbc6-aa3d-488f-a180-dcb8f932217e

import Mathlib

set_option autoImplicit false

open Polynomial

open Polynomial

variable {R : Type*} [CommRing R]

theorem eval_at_nilpotent (f : R[X]) (value : R) (depth : ℕ)
    (vanishes : value ^ depth = 0) :
    f.eval value = ∑ j ∈ Finset.range depth, f.coeff j * value ^ j := by
  rw [Polynomial.eval_eq_sum_range' (n := max (f.natDegree + 1) depth) (by omega)]
  symm
  apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
  intro j _ notIn
  have after : depth ≤ j := Nat.le_of_not_gt (fun h => notIn (Finset.mem_range.mpr h))
  rw [← Nat.add_sub_of_le after, pow_add, vanishes, zero_mul, mul_zero]

theorem solution {R ι κ : Type} [CommRing R]
    (linear : (ι → R) →+ (ι → R)) (lift : (ι → R[X]) →+ (ι → R[X]))
    (initial : ι → R) (polynomial : ℕ → ι → MvPolynomial κ R)
    (neighbor : ι → κ → ι) (value : R) (depth : ℕ) (vanishes : value ^ depth = 0)
    (commutes : ∀ u i, (lift u i).eval value =
      linear (fun a => (u a).eval value) i)
    (actual : ℕ → ι → R) (formal : ℕ → ι → R[X])
    (actual_initial : ∀ i, actual 0 i = initial i)
    (formal_initial : ∀ i, formal 0 i = C (initial i))
    (actual_step : ∀ time i, actual (time + 1) i =
      linear (actual time) i + value * (polynomial time i).eval (fun k => actual time (neighbor i k)))
    (formal_step : ∀ time i, formal (time + 1) i =
      lift (formal time) i + X * (polynomial time i).eval₂ C (fun k => formal time (neighbor i k))) :
    ∀ time i, actual time i = ∑ j ∈ Finset.range depth, (formal time i).coeff j * value ^ j := by
  have specialize (time : ℕ) : actual time = fun i => (formal time i).eval value := by
    induction time with
    | zero =>
      funext i
      rw [actual_initial, formal_initial, eval_C]
    | succ time ih =>
      funext i
      rw [actual_step, formal_step, eval_add, commutes, eval_mul, eval_X, ih]
      congr 1
      have id_eval : (evalRingHom value).comp C = RingHom.id R := by
        ext r
        simp
      have equalSource := MvPolynomial.hom_eval₂ (polynomial time i) C (evalRingHom value)
        (fun k => formal time (neighbor i k))
      rw [id_eval, MvPolynomial.eval₂_id] at equalSource
      exact congrArg (fun x => value * x) equalSource.symm
  intro time i
  rw [specialize time]
  exact eval_at_nilpotent _ value depth vanishes
