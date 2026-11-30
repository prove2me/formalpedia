-- Prove2me | Definitions.hex_c1.hex_72.Def_ALMC_017
-- name    : ALMC_017
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:45:16.892853+00:00
-- url     : https://prove2.me/theorems/c1729291-e24c-556f-bb0e-926dcc281145
-- title:
--   Almost-linear modular composition library, part 017
-- statement:
--   Part `ALMC_017` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.DF.Circuit.CoefficientEval` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_001`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Definitions.hex_8a.hex_88.Def_ALMC_001

section
namespace DivisionFree.Circuit
variable {I O : Type}
theorem eval_map {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (C : Circuit I O) (x : I → R) (o : O) :
    f (C.eval x o) = C.eval (fun i => f (x i)) o := by
  induction C with
  | wire select => rfl
  | zero => simp
  | integer z => simp
  | add => simp [eval_add]
  | neg => simp [eval_neg]
  | mul => simp [eval_mul]
  | comp first second ihFirst ihSecond =>
      simp only [eval_comp_function]
      have hfirst : (fun j => f (first.eval x j)) =
          first.eval (fun i => f (x i)) := by
        funext j
        exact ihFirst x j
      calc
        f (second.eval (first.eval x) o) =
            second.eval (fun j => f (first.eval x j)) o :=
          ihSecond (first.eval x) o
        _ = second.eval (first.eval (fun i => f (x i))) o := by rw [hfirst]
  | pair left right ihLeft ihRight =>
      cases o with
      | inl y =>
          change f (left.eval x y) = left.eval (fun i => f (x i)) y
          exact ihLeft x y
      | inr y =>
          change f (right.eval x y) = right.eval (fun i => f (x i)) y
          exact ihRight x y
  | bundle branches ih =>
      simp only [eval_bundle]
      exact ih o.1 x o.2
theorem eval_coeff_zero {R : Type*} [CommRing R]
    (C : Circuit I O) (x : I → Polynomial R) (o : O) :
    (C.eval x o).coeff 0 = C.eval (fun i => (x i).coeff 0) o := by
  simpa only [Polynomial.constantCoeff_apply] using
    (eval_map (f := Polynomial.constantCoeff) C x o)
end DivisionFree.Circuit
namespace DivisionFree.PolynomialArithmetic
variable {R : Type*} [CommRing R]
theorem coeff_one_add (p q : Polynomial R) :
    (p + q).coeff 1 = p.coeff 1 + q.coeff 1 := by
  simp
theorem coeff_one_neg (p : Polynomial R) :
    (-p).coeff 1 = -p.coeff 1 := by
  simp
theorem coeff_one_mul (p q : Polynomial R) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 :=
  Polynomial.mul_coeff_one p q
theorem coeff_one_int (z : ℤ) :
    ((z : Polynomial R).coeff 1) = 0 := by
  change (Polynomial.C (z : R)).coeff 1 = 0
  exact Polynomial.coeff_C_of_ne_zero (by decide)
end DivisionFree.PolynomialArithmetic
end


