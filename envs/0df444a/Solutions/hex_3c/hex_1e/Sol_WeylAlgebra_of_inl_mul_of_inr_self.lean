-- Prove2me | solution 1 for WeylAlgebra.of_inl_mul_of_inr_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:26:56.925229+00:00
-- url     : https://prove2.me/submissions/08ac4b45-da2a-445a-9c48-a222610ca96c

module
public import Mathlib
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
public import Theorems.hex_30.hex_38.Thm_WeylAlgebra_mkAlgHom_rel

set_option autoImplicit false
@[expose] public section
public section
open WeylAlgebra
variable (R : Type*) [CommRing R] (σ : Type*)
variable {σ}
namespace WeylAlgebra
theorem _root_.solution (i : σ) :
    of R (Sum.inl i) * of R (Sum.inr i) = of R (Sum.inr i) * of R (Sum.inl i) + 1 := by
  simpa only [of, map_mul, map_add, map_one] using
    mkAlgHom_rel (Rel.inl_mul_inr_self (R := R) (σ := σ) i)
end WeylAlgebra
