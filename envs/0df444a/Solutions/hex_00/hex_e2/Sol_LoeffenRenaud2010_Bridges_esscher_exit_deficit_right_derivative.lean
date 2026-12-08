-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.esscher_exit_deficit_right_derivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:19:56.365572+00:00
-- url     : https://prove2.me/submissions/1f81cc29-0eaa-4e4e-b70f-73eb24376c45

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring

open Set
set_option autoImplicit false

theorem solution (ψ J : ℝ → ℝ) (x q φ μ I B W : ℝ)
    (hφ : φ ≠ 0) (hψ0 : ψ 0 = 0) (hJ0 : J 0 = I)
    (hψ : HasDerivWithinAt ψ μ (Ici 0) 0)
    (hJ : HasDerivWithinAt J B (Ici 0) 0) :
    HasDerivWithinAt
      (fun θ : ℝ => Real.exp (θ * x) + (q - ψ θ) * J θ - (q - ψ θ) / (φ - θ) * W)
      (x - μ * I + q * B - (q - φ * μ) / φ ^ 2 * W) (Ici 0) 0 := by
  have ht : HasDerivWithinAt (fun θ : ℝ => θ) 1 (Ici 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt
  have he := (ht.mul_const x).exp
  have hN := (hasDerivWithinAt_const (0 : ℝ) (Ici 0) q).sub hψ
  have hD := (hasDerivWithinAt_const (0 : ℝ) (Ici 0) φ).sub ht
  have hd : (fun θ : ℝ => φ - θ) 0 ≠ 0 := by simpa using hφ
  have hQuot := hN.div hD hd
  have full := (he.add (hN.mul hJ)).sub (hQuot.mul_const W)
  convert full using 1 <;> try rfl
  simp [Pi.sub_apply, hψ0, hJ0]
  ring
