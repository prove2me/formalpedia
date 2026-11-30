-- Prove2me | solution 1 for P2M_WeylAlgebra_bcw_comp___6de809fc362d
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:24:23.646763+00:00
-- url     : https://prove2.me/submissions/9928ddbc-fd9f-47a9-8998-a2ff21c968f9

module
public import Definitions.hex_f1.hex_9c.Def_DixJac_Faithful
public import Definitions.hex_e9.hex_86.Def_DixJac_Construction
public import Theorems.hex_b4.hex_83.Thm_WeylAlgebra_bcw_of
public import Theorems.hex_cb.hex_f7.Thm_WeylAlgebra_nf_monomial
public import Theorems.hex_8b.hex_be.Thm_WeylAlgebra_rep_of
public import Theorems.hex_a4.hex_2a.Thm_WeylAlgebra_rep_x_apply
public import Theorems.hex_02.hex_69.Thm_WeylAlgebra_rep_y_apply
attribute [local simp] WeylAlgebra.nf_monomial
attribute [local simp] WeylAlgebra.rep_of
attribute [local simp] WeylAlgebra.rep_x_apply
attribute [local simp] WeylAlgebra.rep_y_apply



set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
variable [DecidableEq σ] (F : MvPolynomial.RegularFunction R σ σ)
variable {F}
namespace WeylAlgebra
theorem _root_.solution (hJ : IsUnit F.Jacobian.det) :
    (bcw hJ).comp (ι R σ) = (ι R σ).comp (bind₁ F) := by
  apply MvPolynomial.algHom_ext
  intro k
  simp only [AlgHom.comp_apply, ι_X, bind₁_X_right]
  exact bcw_of hJ (Sum.inl k)
end WeylAlgebra
