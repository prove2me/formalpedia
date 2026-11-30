-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_regCarlsonLIntegral_nodes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:57:04.369291+00:00
-- url     : https://prove2.me/submissions/73f3cf5a-9970-44d1-afa6-f0a3a370c025

module
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Theorems.hex_f8.hex_36.Thm_DirichletTransform_analyticOnNhd_carlsonLKernel
public import Theorems.hex_3a.hex_c6.Thm_DirichletTransform_analyticOnNhd_regCarlsonDirichletAverage_nodes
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
theorem _root_.solution (t : ℂ) {b : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) :
    AnalyticOnNhd ℂ (regCarlsonLIntegral t b) carlsonRVariableDomain := by
  have h := analyticOnNhd_regCarlsonDirichletAverage_nodes
    isOpen_carlsonRightHalfPlane convex_carlsonRightHalfPlane
    ((analyticOnNhd_carlsonLKernel t).mono carlsonRightHalfPlane_subset_slitPlane) hb
  exact h.mono (fun _ hz => Set.range_subset_iff.mpr hz)
end DirichletTransform
