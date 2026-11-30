-- Prove2me | solution 1 for DirichletTransform.regCarlsonLContinued_three_node
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:14:11.375849+00:00
-- url     : https://prove2.me/submissions/ba1f0bc9-f1cf-4edd-8a3b-8e95a697c558

module
public import Definitions.hex_f0.hex_fe.Def_Carlson_L_Relations
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_2d.hex_05.Def_Dirichlet_Average_ContinuedRelations
public import Definitions.hex_98.hex_ce.Def_Carlson_L_Associated
public import Theorems.hex_6b.hex_08.Thm_DirichletTransform_IsRegCarlsonContinuation_three_node
public import Theorems.hex_f8.hex_36.Thm_DirichletTransform_analyticOnNhd_carlsonLKernel
public import Theorems.hex_50.hex_69.Thm_DirichletTransform_carlsonRightHalfPlane_subset_slitPlane
public import Theorems.hex_18.hex_e9.Thm_DirichletTransform_convex_carlsonRightHalfPlane
public import Theorems.hex_21.hex_6a.Thm_DirichletTransform_isOpen_carlsonRightHalfPlane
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
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) (i j k : ι) :
    (z i - z j) * regCarlsonLContinued t z hz (b - Pi.single k 1) +
      (z j - z k) * regCarlsonLContinued t z hz (b - Pi.single i 1) +
      (z k - z i) * regCarlsonLContinued t z hz (b - Pi.single j 1) = 0 :=
  (isRegCarlsonLContinuation_continued t hz).three_node convex_carlsonRightHalfPlane
    ((analyticOnNhd_carlsonLKernel t).mono carlsonRightHalfPlane_subset_slitPlane)
    (Set.range_subset_iff.mpr hz) isOpen_carlsonRightHalfPlane b i j k
end DirichletTransform
