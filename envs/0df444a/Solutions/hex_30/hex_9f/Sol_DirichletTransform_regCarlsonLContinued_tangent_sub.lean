-- Prove2me | solution 1 for DirichletTransform.regCarlsonLContinued_tangent_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:19:57.118565+00:00
-- url     : https://prove2.me/submissions/b44e3ae2-b698-490f-9593-e6a2ea44fdd2

module
public import Definitions.hex_f0.hex_fe.Def_Carlson_L_Relations
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_2d.hex_05.Def_Dirichlet_Average_ContinuedRelations
public import Definitions.hex_98.hex_ce.Def_Carlson_L_Associated
public import Theorems.hex_dd.hex_3b.Thm_DirichletTransform_isRegCarlsonContinuation_deriv_LKernel
public import Theorems.hex_24.hex_9a.Thm_DirichletTransform_IsRegCarlsonContinuation_tangent_sub
public import Theorems.hex_f8.hex_36.Thm_DirichletTransform_analyticOnNhd_carlsonLKernel
public import Theorems.hex_50.hex_69.Thm_DirichletTransform_carlsonRightHalfPlane_subset_slitPlane
public import Theorems.hex_18.hex_e9.Thm_DirichletTransform_convex_carlsonRightHalfPlane
public import Theorems.hex_52.hex_f4.Thm_DirichletTransform_isRegCarlsonLContinuation_continued


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) (i j : ι) :
    (z i - z j) * (t * regCarlsonLContinued (t - 1) z hz b +
      regCarlsonRContinued (t - 1) z hz b) =
        regCarlsonLContinued t z hz (b - Pi.single j 1) -
          regCarlsonLContinued t z hz (b - Pi.single i 1) :=
  (isRegCarlsonLContinuation_continued t hz).tangent_sub convex_carlsonRightHalfPlane
    ((analyticOnNhd_carlsonLKernel t).mono carlsonRightHalfPlane_subset_slitPlane)
    (Set.range_subset_iff.mpr hz) (isRegCarlsonContinuation_deriv_LKernel t hz) b i j
end DirichletTransform
