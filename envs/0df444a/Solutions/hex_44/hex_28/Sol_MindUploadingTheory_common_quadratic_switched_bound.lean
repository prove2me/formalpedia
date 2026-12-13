-- Prove2me | solution 1 for MindUploadingTheory.common_quadratic_switched_bound
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-13T04:50:02.235663+00:00
-- url     : https://prove2.me/submissions/82cddd4e-da1a-45dd-bf46-98f52fdd8053

import Definitions.hex_33.hex_c4.Def_MUT_SwitchedDynamics
open scoped BigOperators
open MindUploadingTheory

theorem solution (n : ℕ) {Mode : Type}
    (A : Mode → (Fin n → ℝ) → (Fin n → ℝ))
    (P : Fin n → Fin n → ℝ) (lower upper rho : ℝ)
    (hl : 0 < lower) (hu : 0 ≤ upper) (hr : 0 ≤ rho ∧ rho < 1)
    (hsize : ∀ x, lower * squaredSize x ≤ covQuadratic P x ∧
      covQuadratic P x ≤ upper * squaredSize x)
    (hdecay : ∀ mode x, covQuadratic P (A mode x) ≤ rho * covQuadratic P x)
    (schedule : ℕ → Mode) (x0 : Fin n → ℝ) :
    ∀ t : ℕ, squaredSize (switchedRun A schedule x0 t) ≤
      (upper/lower) * rho^t * squaredSize x0 := by
  have hQ : ∀ t : ℕ, covQuadratic P (switchedRun A schedule x0 t) ≤
      rho^t * covQuadratic P x0 := by
    intro t
    induction t with
    | zero => simp [switchedRun]
    | succ k ih =>
      show covQuadratic P (A (schedule k) (switchedRun A schedule x0 k)) ≤
        rho^(k+1) * covQuadratic P x0
      calc covQuadratic P (A (schedule k) (switchedRun A schedule x0 k))
          ≤ rho * covQuadratic P (switchedRun A schedule x0 k) :=
            hdecay (schedule k) (switchedRun A schedule x0 k)
        _ ≤ rho * (rho^k * covQuadratic P x0) :=
            mul_le_mul_of_nonneg_left ih hr.1
        _ = rho^(k+1) * covQuadratic P x0 := by rw [pow_succ', mul_assoc]
  intro t
  have hlow := (hsize (switchedRun A schedule x0 t)).1
  have hup0 := (hsize x0).2
  have hpow : 0 ≤ rho^t := pow_nonneg hr.1 t
  have h2 : lower * squaredSize (switchedRun A schedule x0 t) ≤
      rho^t * (upper * squaredSize x0) := by
    calc lower * squaredSize (switchedRun A schedule x0 t)
        ≤ covQuadratic P (switchedRun A schedule x0 t) := hlow
      _ ≤ rho^t * covQuadratic P x0 := hQ t
      _ ≤ rho^t * (upper * squaredSize x0) := mul_le_mul_of_nonneg_left hup0 hpow
  have e : upper * rho^t * squaredSize x0 = rho^t * (upper * squaredSize x0) := by
    rw [mul_comm upper (rho^t), mul_assoc]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hl, e, mul_comm]
  exact h2
