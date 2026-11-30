-- Prove2me | solution 1 for DirichletTransform.continuedRegCarlsonCauchyRepresentation_eq_of_disks
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:48:08.459956+00:00
-- url     : https://prove2.me/submissions/bd6e098d-de56-4475-a276-f7744f373b4b

module
public import Definitions.hex_e9.hex_0f.Def_Dirichlet_Average_ResolventContinuation
public import Definitions.hex_66.hex_33.Def_Dirichlet_Average_HolomorphicDomain
public import Definitions.hex_00.hex_be.Def_SeveralComplexVariables_ContourIntegral
public import Definitions.hex_c1.hex_3a.Def_Dirichlet_Average_CauchyContinuation
public import Theorems.hex_f4.hex_f4.Thm_DirichletTransform_isRegCarlsonContinuation_continuedRegCarlsonCauchyRepresentation
public import Theorems.hex_15.hex_5b.Thm_DirichletTransform_IsRegCarlsonContinuation_eq


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Set Metric
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (n : ℕ)
    {f : ℂ → ℂ} {z : ι → ℂ} {c d : ℂ} {R S : ℝ}
    (hR : 0 < R) (hS : 0 < S)
    (hfR : DiffContOnCl ℂ f (ball c R)) (hfS : DiffContOnCl ℂ f (ball d S))
    (hzR : Set.range z ⊆ ball c R) (hzS : Set.range z ⊆ ball d S) (b : ι → ℂ) :
    continuedRegCarlsonCauchyRepresentation n b z c R f =
      continuedRegCarlsonCauchyRepresentation n b z d S f :=
  congrFun ((isRegCarlsonContinuation_continuedRegCarlsonCauchyRepresentation n hR hfR hzR).eq
    (isRegCarlsonContinuation_continuedRegCarlsonCauchyRepresentation n hS hfS hzS)) b
end DirichletTransform
