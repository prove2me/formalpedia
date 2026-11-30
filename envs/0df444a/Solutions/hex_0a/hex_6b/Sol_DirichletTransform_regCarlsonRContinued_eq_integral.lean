-- Prove2me | solution 1 for DirichletTransform.regCarlsonRContinued_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:18:43.643945+00:00
-- url     : https://prove2.me/submissions/133cf6ca-625c-4f88-ae94-a8b2834bdee9

module
public import Definitions.hex_9b.hex_60.Def_Carlson_R_Integral
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Theorems.hex_9a.hex_33.Thm_DirichletTransform_IsRegCarlsonRContinuation_eq_integral
public import Theorems.hex_eb.hex_be.Thm_DirichletTransform_isRegCarlsonRContinuation_continued

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) {b z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) (hb : b ∈ mvBetaConvergent) :
    regCarlsonRContinued t z hz b = regCarlsonRIntegral t b z :=
  (isRegCarlsonRContinuation_continued t hz).eq_integral hb
end DirichletTransform
