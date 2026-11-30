-- Prove2me | solution 1 for WeylAlgebra.y_mul_x
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:56:24.844417+00:00
-- url     : https://prove2.me/submissions/f5c171a6-4db6-4733-b0b1-f67fac0fc0d0

module
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Theorems.hex_62.hex_74.Thm_WeylAlgebra_of_inl_mul_of_inr_of_ne
public import Theorems.hex_3c.hex_1e.Thm_WeylAlgebra_of_inl_mul_of_inr_self


set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable (R : Type*) [CommRing R] {σ : Type*}
variable {R}
namespace WeylAlgebra
theorem _root_.solution [DecidableEq σ] (i j : σ) :
    y R j * x R i = x R i * y R j - if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij
    rw [of_inl_mul_of_inr_self]
    abel
  · rw [of_inl_mul_of_inr_of_ne R hij, sub_zero]
end WeylAlgebra
