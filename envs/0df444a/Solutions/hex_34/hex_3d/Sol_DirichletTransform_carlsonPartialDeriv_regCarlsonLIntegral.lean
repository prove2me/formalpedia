-- Prove2me | solution 1 for DirichletTransform.carlsonPartialDeriv_regCarlsonLIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:27:47.139637+00:00
-- url     : https://prove2.me/submissions/60afa6be-dae5-4ac7-b556-2bf6595064ae

module
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Theorems.hex_f8.hex_36.Thm_DirichletTransform_analyticOnNhd_carlsonLKernel
public import Theorems.hex_e3.hex_14.Thm_DirichletTransform_regCarlsonDirichletAverage_deriv_LKernel
public import Theorems.hex_47.hex_9b.Thm_DirichletTransform_addDirichletUnit_mem_mvBetaConvergent
public import Theorems.hex_86.hex_81.Thm_DirichletTransform_carlsonPartialDeriv_regCarlsonDirichletAverage_of_analyticOnNhd
public import Theorems.hex_50.hex_69.Thm_DirichletTransform_carlsonRightHalfPlane_subset_slitPlane
public import Theorems.hex_18.hex_e9.Thm_DirichletTransform_convex_carlsonRightHalfPlane
public import Theorems.hex_21.hex_6a.Thm_DirichletTransform_isOpen_carlsonRightHalfPlane


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) (i : ι) :
    carlsonPartialDeriv i (regCarlsonLIntegral t b) z =
      b i * (t * regCarlsonLIntegral (t - 1) (addDirichletUnit b i) z +
        regCarlsonRIntegral (t - 1) (addDirichletUnit b i) z) := by
  change carlsonPartialDeriv i (fun z => regCarlsonDirichletAverage b z (carlsonLKernel t)) z = _
  rw [carlsonPartialDeriv_regCarlsonDirichletAverage_of_analyticOnNhd
      isOpen_carlsonRightHalfPlane convex_carlsonRightHalfPlane
      ((analyticOnNhd_carlsonLKernel t).mono carlsonRightHalfPlane_subset_slitPlane)
      hb (Set.range_subset_iff.mpr hz),
    regCarlsonDirichletAverage_deriv_LKernel t (addDirichletUnit_mem_mvBetaConvergent hb i) hz]
end DirichletTransform
