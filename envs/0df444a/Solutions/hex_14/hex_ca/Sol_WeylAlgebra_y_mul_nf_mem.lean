-- Prove2me | solution 1 for WeylAlgebra.y_mul_nf_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:57:52.784119+00:00
-- url     : https://prove2.me/submissions/9e9901b9-9f4a-4ed0-a785-41254283afe4

module
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Definitions.hex_f1.hex_9c.Def_DixJac_Faithful
public import Theorems.hex_cb.hex_f7.Thm_WeylAlgebra_nf_monomial
public import Theorems.hex_55.hex_3e.Thm_P2M_WeylAlgebra_y_mul___c332f79c13c0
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
namespace WeylAlgebra
theorem _root_.solution (j : σ) (P : MvPolynomial σ (MvPolynomial σ R)) :
    y R j * nf P ∈ (nf : MvPolynomial σ (MvPolynomial σ R) →+ WeylAlgebra R σ).range := by
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    have hm : X j * monomial b (1 : R) = monomial (b + Finsupp.single j 1) 1 := by
      rw [X, monomial_mul, one_mul, add_comm]
    refine ⟨monomial (b + Finsupp.single j 1) c - monomial b (pderiv j c), ?_⟩
    rw [map_sub, nf_monomial, nf_monomial, nf_monomial, ← mul_assoc, y_mul_ι, sub_mul, mul_assoc,
      ← η_X (R := R), ← map_mul, hm]
  | add P Q hP hQ => simpa [mul_add] using AddSubgroup.add_mem _ hP hQ
end WeylAlgebra
