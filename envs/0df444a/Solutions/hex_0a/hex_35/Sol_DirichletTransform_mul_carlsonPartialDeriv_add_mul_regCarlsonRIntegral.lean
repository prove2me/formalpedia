-- Prove2me | solution 1 for DirichletTransform.mul_carlsonPartialDeriv_add_mul_regCarlsonRIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:19:05.172131+00:00
-- url     : https://prove2.me/submissions/93b87f7c-07e2-4f05-964d-59af1707f0a4

module
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Theorems.hex_15.hex_9a.Thm_DirichletTransform_regCarlsonRIntegral_eq_update_add_one
public import Theorems.hex_15.hex_61.Thm_DirichletTransform_carlsonPartialDeriv_regCarlsonRIntegral


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    (t : ℂ) {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent)
    (hz : z ∈ carlsonRVariableDomain) (i : ι) :
    z i * carlsonPartialDeriv i (regCarlsonRIntegral t b) z +
      b i * regCarlsonRIntegral t b z =
        b i * ((∑ j, b j) + t) * regCarlsonRIntegral t (addDirichletUnit b i) z := by
  rw [carlsonPartialDeriv_regCarlsonRIntegral t hb hz]
  linear_combination b i * regCarlsonRIntegral_eq_update_add_one t hb hz i
end DirichletTransform
