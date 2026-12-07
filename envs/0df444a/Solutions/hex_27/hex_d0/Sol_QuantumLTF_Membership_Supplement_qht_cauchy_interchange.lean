-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_cauchy_interchange
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-06T21:20:57.303417+00:00
-- url     : https://prove2.me/submissions/997b1201-4388-4fd3-b2f7-7dc3ef276419

import Mathlib
open MeasureTheory
open Complex
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem solution (k : ℕ) (u : ℝ → ℂ) (G : ℝ → ℂ → ℂ)
    (hG : ∀ x, Differentiable ℂ (G x))
    (hF : Differentiable ℂ (fun z => ∫ x, u x * G x z))
    (hprod : Integrable (fun p : ℝ × ℝ =>
      u p.1 * (deriv (circleMap 0 1) p.2 *
        ((1/(circleMap 0 1 p.2)^(k+1))*G p.1 (circleMap 0 1 p.2))))
      (volume.prod (volume.restrict (Set.Icc 0 (2*Real.pi))))) :
    (∫ x, u x * iteratedDeriv k (G x) 0) =
      iteratedDeriv k (fun z => ∫ x, u x * G x z) 0 := by
  let Q : ℂ := 2*Real.pi*I/k.factorial
  let F (z : ℂ) := ∫ x, u x * G x z
  let a (t : ℝ) := deriv (circleMap 0 1) t
  let w (t : ℝ) := 1/(circleMap 0 1 t)^(k+1)
  let J := Set.Icc (0:ℝ) (2*Real.pi)
  have hQ : Q ≠ 0 := by dsimp [Q]; simp [Real.pi_ne_zero,Nat.factorial_ne_zero]
  have Cauchy (E : ℂ → ℂ) (hE : Differentiable ℂ E) :
      (∫ t in J, a t*(w t*E (circleMap 0 1 t))) = Q*iteratedDeriv k E 0 := by
    have H := hE.diffContOnCl.circleIntegral_one_div_sub_center_pow_smul
      (c := (0:ℂ)) (R := 1) (by norm_num) k
    rw [circleIntegral_def_Icc] at H
    simpa only [Q,J,a,w,sub_zero,smul_eq_mul] using H
  apply mul_left_cancel₀ hQ
  rw [← Cauchy F hF]
  rw [← integral_const_mul]
  have hswap : (∫ x, ∫ t in J, u x * (a t*(w t*G x (circleMap 0 1 t)))) =
      ∫ t in J, ∫ x, u x * (a t*(w t*G x (circleMap 0 1 t))) :=
    integral_integral_swap hprod
  calc
    _ = ∫ x, ∫ t in J, u x * (a t*(w t*G x (circleMap 0 1 t))) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [integral_const_mul, Cauchy (G x) (hG x)]
      ring
    _ = ∫ t in J, ∫ x, u x * (a t*(w t*G x (circleMap 0 1 t))) := hswap
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with t
      unfold F
      simp only [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      ring
