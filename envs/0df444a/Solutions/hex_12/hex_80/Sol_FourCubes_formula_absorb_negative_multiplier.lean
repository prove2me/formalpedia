-- Prove2me | solution 1 for FourCubes.formula_absorb_negative_multiplier
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:19:05.707864+00:00
-- url     : https://prove2.me/submissions/a2470361-245e-42a2-b5ac-bffe309f735e

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Theorems.hex_ab.hex_b1.Thm_FourCubes_formula_of_zero_D

set_option autoImplicit false


section

/-!
# The eleven-parameter four-cube formula

The forward formula is the one in the English v1.2 preprint. The definitions
follow its six linear forms and its four signed products. All evaluation uses
ring operations. The nonzero polynomial used for cancellation is distinct from
its value at a particular input, which is allowed to vanish.
-/

namespace FourCubes



namespace Eisenstein

variable {R : Type*} [CommRing R]



























private theorem conj_conj (a : Eisenstein R) : conj (conj a) = a := by
  ext <;> simp only [conj] <;> ring

private theorem conj_mul (a b : Eisenstein R) : conj (a * b) = conj a * conj b := by
  ext <;> simp only [conj, mul_re, mul_im] <;> ring

private theorem generator_mul_conj (r s : R) :
    generator r s * conj (generator r s) = scalar (norm r s) := by
  ext <;> simp only [generator, conj, norm, scalar, mul_re, mul_im] <;> ring

private theorem scalar_mul (a b : R) : scalar a * scalar b = scalar (a * b) := by
  ext <;> simp [scalar]

private theorem lambda_scalar_mul (d : R) (a : Eisenstein R) :
    lambda (scalar d * a) = d * lambda a := by
  simp [lambda, scalar]
  ring

end Eisenstein

open Eisenstein (conj generator lambda norm omega scalar)







namespace Quadruple

variable {R S : Type*}















end Quadruple



section Formula

variable {R : Type*} [CommRing R]




































private theorem cubic_eq_products (v : Triple R) : cubic v = products (lines v) := by
  ext <;>
    simp [cubic, products, lines, line1, line2, line3, line4, line5, line6,
      Eisenstein.lambda, Eisenstein.omega, Eisenstein.conj, Eisenstein.scalar] <;>
    ring



private theorem extract1 (p : Parameters R) :
    line1 (recoveryVector p) =
      (generator p.r1 p.s1 * generator p.r2 p.s2) * (factors p).h1 := by
  ext <;>
    simp [line1, recoveryVector, Parameters.D, Parameters.d1, Parameters.d2, Parameters.d3,
      factors, lift, v1, v2, v3, Eisenstein.scalar, Eisenstein.omega, Eisenstein.norm,
      Eisenstein.generator, Eisenstein.conj] <;>
    ring

private theorem extract2 (p : Parameters R) :
    line2 (recoveryVector p) =
      (generator p.r1 p.s1 * conj (generator p.r2 p.s2)) * (factors p).h2 := by
  ext <;>
    simp [line2, line1, recoveryVector, Parameters.D, Parameters.d1, Parameters.d2, Parameters.d3,
      factors, lift, v1, v2, v3, Eisenstein.scalar, Eisenstein.omega, Eisenstein.norm,
      Eisenstein.generator, Eisenstein.conj] <;>
    ring

private theorem extract3 (p : Parameters R) :
    line3 (recoveryVector p) =
      (generator p.r1 p.s1 * generator p.r3 p.s3) * (factors p).h3 := by
  ext <;>
    simp [line3, line1, recoveryVector, Parameters.D, Parameters.d1, Parameters.d2, Parameters.d3,
      factors, lift, v1, v2, v3, Eisenstein.scalar, Eisenstein.omega, Eisenstein.norm,
      Eisenstein.generator, Eisenstein.conj] <;>
    ring

private theorem extract4 (p : Parameters R) :
    line4 (recoveryVector p) =
      (generator p.r1 p.s1 * conj (generator p.r3 p.s3)) * (factors p).h4 := by
  ext <;>
    simp [line4, line1, recoveryVector, Parameters.D, Parameters.d1, Parameters.d2, Parameters.d3,
      factors, lift, v1, v2, v3, Eisenstein.scalar, Eisenstein.omega, Eisenstein.norm,
      Eisenstein.generator, Eisenstein.conj] <;>
    ring

private theorem extract5 (p : Parameters R) :
    line5 (recoveryVector p) =
      (generator p.r2 p.s2 * generator p.r3 p.s3) * (factors p).h5 := by
  ext <;>
    simp [line5, recoveryVector, Parameters.D, Parameters.d1, Parameters.d2, Parameters.d3,
      factors, lift, v1, v2, v3, Eisenstein.scalar, Eisenstein.omega, Eisenstein.norm,
      Eisenstein.generator, Eisenstein.conj] <;>
    ring

private theorem extract6 (p : Parameters R) :
    line6 (recoveryVector p) =
      (generator p.r2 p.s2 * conj (generator p.r3 p.s3)) * (factors p).h6 := by
  ext <;>
    simp [line6, recoveryVector, Parameters.D, Parameters.d1, Parameters.d2, Parameters.d3,
      factors, lift, v1, v2, v3, Eisenstein.scalar, Eisenstein.omega, Eisenstein.norm,
      Eisenstein.generator, Eisenstein.conj] <;>
    ring

private theorem lambda_extract {a b c x y z : Eisenstein R} {d : R}
    (h : a * b * c = scalar d) :
    lambda ((a * x) * (b * y) * (c * z)) = d * lambda (x * y * z) := by
  calc
    _ = lambda ((a * b * c) * (x * y * z)) := by
      congr 1
      ac_rfl
    _ = _ := by rw [h, Eisenstein.lambda_scalar_mul]

private theorem products_recovery (p : Parameters R) :
    products (lines (recoveryVector p)) = (products (factors p)).scale p.D := by
  let e1 := generator p.r1 p.s1
  let e2 := generator p.r2 p.s2
  let e3 := generator p.r3 p.s3
  have hD : (e1 * conj e1) * (e2 * conj e2) * (e3 * conj e3) = scalar p.D := by
    simp only [e1, e2, e3, Eisenstein.generator_mul_conj, Eisenstein.scalar_mul]
    rfl
  ext
  · simp only [products, lines, Quadruple.scale, extract1, extract3, extract6,
      Eisenstein.conj_mul, Eisenstein.conj_conj]
    apply lambda_extract
    calc
      _ = (e1 * conj e1) * (e2 * conj e2) * (e3 * conj e3) := by
        change (conj e1 * conj e2) * (e1 * e3) * (e2 * conj e3) = _
        ac_rfl
      _ = _ := hD
  · simp only [products, lines, Quadruple.scale, extract2, extract4, extract6,
      Eisenstein.conj_mul, Eisenstein.conj_conj, mul_neg]
    apply congrArg (fun r : R => -r)
    apply lambda_extract
    calc
      _ = (e1 * conj e1) * (e2 * conj e2) * (e3 * conj e3) := by
        change (conj e1 * e2) * (e1 * conj e3) * (conj e2 * e3) = _
        ac_rfl
      _ = _ := hD
  · simp only [products, lines, Quadruple.scale, extract1, extract4, extract5,
      Eisenstein.conj_mul, Eisenstein.conj_conj, mul_neg]
    apply congrArg (fun r : R => -r)
    apply lambda_extract
    calc
      _ = (e1 * conj e1) * (e2 * conj e2) * (e3 * conj e3) := by
        change (e1 * e2) * (conj e1 * e3) * (conj e2 * conj e3) = _
        ac_rfl
      _ = _ := hD
  · simp only [products, lines, Quadruple.scale, extract2, extract3, extract5,
      Eisenstein.conj_mul, Eisenstein.conj_conj]
    apply lambda_extract
    calc
      _ = (e1 * conj e1) * (e2 * conj e2) * (e3 * conj e3) := by
        change (e1 * conj e2) * (conj e1 * conj e3) * (e2 * e3) = _
        ac_rfl
      _ = _ := hD

/-- The preprint's polynomial identity D G = k F(R), before cancellation. -/
private theorem formula_mul_D (p : Parameters R) :
    (formula p).scale p.D = (cubic (recoveryVector p)).scale p.k := by
  rw [formula, cubic_eq_products, products_recovery]
  ext <;> simp only [Quadruple.scale] <;> ring

/-- Multiplying the cubic input by a scalar multiplies all outputs by its cube. -/
private theorem cubic_scale (v : Triple R) (d : R) :
    cubic ⟨d*v.a,d*v.b,d*v.c⟩ = (cubic v).scale (d^3) := by
  ext <;> simp only [cubic,Quadruple.scale] <;> ring



end Formula








































end FourCubes

end

section

namespace FourCubes
namespace Quadruple

private theorem scale_scale {R : Type*} [CommRing R] (x : Quadruple R) (a b : R) :
    (x.scale b).scale a = x.scale (a*b) := by
  ext <;> simp only [scale, mul_assoc]





private theorem scale_injective {R : Type*} [CommRing R] [IsDomain R] {a : R} (ha : a ≠ 0)
    {x y : Quadruple R} (h : x.scale a = y.scale a) : x=y :=
  Quadruple.ext
    (mul_left_cancel₀ ha (congrArg Quadruple.x h))
    (mul_left_cancel₀ ha (congrArg Quadruple.y h))
    (mul_left_cancel₀ ha (congrArg Quadruple.z h))
    (mul_left_cancel₀ ha (congrArg Quadruple.w h))





end Quadruple

namespace Recovery









end Recovery



/-- The sign of the multiplier can be absorbed into the four inputs that enter R linearly. -/
theorem _root_.solution (p : Parameters ℤ) :
    formula {p with u := -p.u, v := -p.v, n := -p.n, t := -p.t, k := -p.k} = formula p := by
  let p' := {p with u := -p.u, v := -p.v, n := -p.n, t := -p.t, k := -p.k}
  change formula p' = formula p
  by_cases hD : p.D = 0
  · rw [formula_of_zero_D p' hD,formula_of_zero_D p hD]
  · let R := recoveryVector p
    have hR : recoveryVector p' = ⟨(-1)*R.a,(-1)*R.b,(-1)*R.c⟩ := by
      simp [p',R,recoveryVector,Parameters.D,Parameters.d1,Parameters.d2,Parameters.d3,add_comm]
    apply Quadruple.scale_injective hD
    calc
      (formula p').scale p.D = (cubic (recoveryVector p')).scale (-p.k) := formula_mul_D p'
      _ = (cubic R).scale p.k := by
        rw [hR,cubic_scale,Quadruple.scale_scale]
        norm_num
      _ = (formula p).scale p.D := (formula_mul_D p).symm







end FourCubes

end
