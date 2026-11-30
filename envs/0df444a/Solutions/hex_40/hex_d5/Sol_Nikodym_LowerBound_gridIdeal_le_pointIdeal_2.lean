-- Prove2me | solution 2 for Nikodym.LowerBound.gridIdeal_le_pointIdeal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T19:06:06.567148+00:00
-- url     : https://prove2.me/submissions/20a582ac-c83c-4833-b1d4-d259c7eeaf17

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]

theorem solution (x : Fin d → F) :
    gridIdeal (fun _ ↦ gridPoly F K) ≤ pointIdeal (fun i ↦ algebraMap F K (x i)) := by
  rw [gridIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, pointIdeal, RingHom.mem_ker, Z]
  have e : MvPolynomial.eval (fun i ↦ algebraMap F K (x i)) (Polynomial.aeval (X i) (gridPoly F K)) =
      Polynomial.eval (algebraMap F K (x i)) (gridPoly F K) := by
    generalize gridPoly F K = p
    induction p using Polynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | monomial n a h => simp [pow_succ, ← mul_assoc] at h ⊢
  rw [e, gridPoly, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ (x i)) (by simp)

