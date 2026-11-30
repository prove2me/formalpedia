-- Prove2me | solution 1 for P2M_WeylAlgebra_eq___of_commute_92213b7844a8
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:26:40.056134+00:00
-- url     : https://prove2.me/submissions/6c72f61e-3022-4451-a8ba-22c0274504dd

module
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Definitions.hex_f1.hex_9c.Def_DixJac_Faithful
public import Theorems.hex_cb.hex_f7.Thm_WeylAlgebra_nf_monomial
public import Theorems.hex_e5.hex_11.Thm_WeylAlgebra_rep_injective
public import Theorems.hex_e2.hex_47.Thm_P2M_WeylAlgebra_rep___apply_fdd9bafd92c6
public import Theorems.hex_8b.hex_be.Thm_WeylAlgebra_rep_of
public import Theorems.hex_a4.hex_2a.Thm_WeylAlgebra_rep_x_apply
public import Theorems.hex_02.hex_69.Thm_WeylAlgebra_rep_y_apply
attribute [local simp] WeylAlgebra.rep_of
attribute [local simp] WeylAlgebra.rep_x_apply
attribute [local simp] WeylAlgebra.rep_y_apply


attribute [local simp] WeylAlgebra.nf_monomial

set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable {R : Type*} [CommRing R] {σ : Type*}
variable [IsDomain R] [CharZero R]
namespace WeylAlgebra
theorem _root_.solution (z : WeylAlgebra R σ) (h : ∀ j, Commute z (x R j)) :
    z = ι R σ (rep R σ z 1) := by
  have hz : ∀ p, rep R σ z p = p * rep R σ z 1 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      have : C a = a • (1 : MvPolynomial σ R) := by rw [smul_eq_C_mul, mul_one]
      rw [this, map_smul, smul_mul_assoc, one_mul]
    | add p q hp hq => rw [map_add, hp, hq, add_mul]
    | mul_X p j hp =>
      have := congrArg (fun f => f p) (congrArg (rep R σ) (h j).eq)
      simp only [map_mul, Module.End.mul_apply, rep_x_apply] at this
      rw [mul_comm p (X j), this, hp]
      ring
  apply rep_injective
  refine LinearMap.ext fun p => ?_
  rw [hz, rep_ι_apply, mul_comm]
end WeylAlgebra
