-- Prove2me | solution 1 for P2M_WeylAlgebra___mul_x_57d38df5970d
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:49:08.242544+00:00
-- url     : https://prove2.me/submissions/df85cf48-38da-40e1-9a52-7183c7f90edf

module
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Theorems.hex_1b.hex_24.Thm_WeylAlgebra_y_mul_x
public import Theorems.hex_8b.hex_66.Thm_P2M_WeylAlgebra_y_commute___c794a12d848b

set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable (R : Type*) [CommRing R] {σ : Type*}
variable {R}
variable (R σ)
variable {R σ}
namespace WeylAlgebra
theorem _root_.solution (i : σ) (q : MvPolynomial σ R) :
    η R σ q * x R i = x R i * η R σ q - η R σ (pderiv i q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C r =>
    simp [Algebra.commutes]
  | add p q hp hq =>
    simp only [map_add, add_mul, hp, hq, mul_add]
    abel
  | mul_X q j hq =>
    have hc := (y_commute_η (R := R) j (pderiv i q)).eq
    rw [map_mul, η_X, mul_assoc, y_mul_x, mul_sub, ← mul_assoc, hq, sub_mul, Derivation.leibniz,
      pderiv_X]
    by_cases h : i = j
    · subst h
      simp only [Pi.single_eq_same, ite_true, smul_eq_mul, mul_one, map_add, map_mul, η_X]
      rw [← hc]
      noncomm_ring
    · have h' : j ≠ i := Ne.symm h
      simp only [Pi.single_apply, h, h', ite_false, smul_eq_mul, mul_zero, zero_add,
        map_mul, η_X]
      rw [← hc]
      noncomm_ring
end WeylAlgebra
