-- Prove2me | solution 1 for DirichletTransform.isRegCarlsonRContinuation_regCarlsonRSlit_of_convexHull
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:06:14.357739+00:00
-- url     : https://prove2.me/submissions/ea59cf61-e0a4-4457-b3b3-299bec956dc1

module
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_bf.hex_90.Def_Dirichlet_Average_IntegralDomain
public import Definitions.hex_c1.hex_3a.Def_Dirichlet_Average_CauchyContinuation
public import Definitions.hex_2c.hex_52.Def_Carlson_R_SlitIntegral
public import Theorems.hex_55.hex_39.Thm_DirichletTransform_isJointRegCarlsonContinuationOn_regCarlsonRSlit
public import Theorems.hex_84.hex_59.Thm_DirichletTransform_IsJointRegCarlsonContinuationOn_isRegCarlsonContinuation


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set Metric
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ)
    {z : ι → ℂ} (hz : convexHull ℝ (Set.range z) ⊆ slitPlane) :
    IsRegCarlsonRContinuation t z (fun b => regCarlsonRSlit t b z) :=
  (isJointRegCarlsonContinuationOn_regCarlsonRSlit t).isRegCarlsonContinuation hz
end DirichletTransform
