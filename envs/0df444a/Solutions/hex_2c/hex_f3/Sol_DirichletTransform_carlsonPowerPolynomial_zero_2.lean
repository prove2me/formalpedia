-- Prove2me | solution 2 for DirichletTransform.carlsonPowerPolynomial_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:24:38.651967+00:00
-- url     : https://prove2.me/submissions/ad4ea958-d289-46b9-b105-686dae9ffcef

module
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Definitions.hex_01.hex_04.Def_Carlson_RPolynomial_Coefficients
set_option autoImplicit true
@[expose] public section
open Complex Finset
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
theorem solution (z : ι → ℂ) :
    carlsonPowerPolynomial 0 z = 1 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
