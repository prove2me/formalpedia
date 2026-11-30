-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_regCarlsonRContinued
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:17:34.033593+00:00
-- url     : https://prove2.me/submissions/1a336478-3514-4634-b61f-6a0e80a98135

module
public import Definitions.hex_9b.hex_60.Def_Carlson_R_Integral
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Theorems.hex_ef.hex_f0.Thm_DirichletTransform_IsRegCarlsonRContinuation_analyticOnNhd
public import Theorems.hex_eb.hex_be.Thm_DirichletTransform_isRegCarlsonRContinuation_continued
public import Theorems.hex_17.hex_50.Thm_DirichletTransform_IsRegCarlsonContinuation_analyticOnNhd


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) :
    AnalyticOnNhd ℂ (regCarlsonRContinued t z hz) Set.univ :=
  (isRegCarlsonRContinuation_continued t hz).analyticOnNhd
end DirichletTransform
