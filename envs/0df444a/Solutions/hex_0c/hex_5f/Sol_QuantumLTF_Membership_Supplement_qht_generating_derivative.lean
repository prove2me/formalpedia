-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_generating_derivative
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-06T21:20:58.062226+00:00
-- url     : https://prove2.me/submissions/f2c9b7f5-de9d-4e82-b50d-d55976961b50

import Mathlib
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

private noncomputable def he (k : ℕ) : Polynomial ℂ :=
  (Polynomial.hermite k).map (Int.castRingHom ℂ)

theorem solution (k : ℕ) (v s : ℂ) :
    iteratedDeriv k (fun z : ℂ => Complex.exp (v*z-z^2/2)) s =
      ((Polynomial.hermite k).map (Int.castRingHom ℂ)).eval (v-s) * Complex.exp (v*s-s^2/2) := by
  change _ = (he k).eval (v-s) * _
  induction k generalizing s with
  | zero =>
    simp [he,Polynomial.hermite_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun z : ℂ => Complex.exp (v*z-z^2/2)) =
      (fun z => (he k).eval (v-z)*Complex.exp (v*z-z^2/2)) from funext ih]
    have h₀ : HasDerivAt (fun z : ℂ => v-z) (-1) s := (hasDerivAt_id s).const_sub v
    have h₁ : HasDerivAt (fun z : ℂ => (he k).eval (v-z))
        (-((he k).derivative.eval (v-s))) s := by
      simpa only [Function.comp_def,mul_neg,mul_one] using ((he k).hasDerivAt (v-s)).comp s h₀
    have h₂ : HasDerivAt (fun z : ℂ => v*z-z^2/2) (v-s) s := by
      convert (((hasDerivAt_id s).const_mul v).sub (((hasDerivAt_id s).pow 2).div_const 2)) using 1 <;>
        try rfl
      simp only [Nat.cast_ofNat,Nat.reduceSubDiff,pow_one,mul_one,id_eq]
      ring
    have h₃ : HasDerivAt (fun z => (he k).eval (v-z)*Complex.exp (v*z-z^2/2))
        (-((he k).derivative.eval (v-s))*Complex.exp (v*s-s^2/2) +
        (he k).eval (v-s)*(Complex.exp (v*s-s^2/2)*(v-s))) s := by
      simpa only [Pi.mul_def] using! h₁.mul h₂.cexp
    rw [h₃.deriv]
    have hs : he (k+1) = Polynomial.X*he k-(he k).derivative := by
      unfold he
      simp [Polynomial.hermite_succ,Polynomial.derivative_map]
    rw [hs,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X]
    ring
