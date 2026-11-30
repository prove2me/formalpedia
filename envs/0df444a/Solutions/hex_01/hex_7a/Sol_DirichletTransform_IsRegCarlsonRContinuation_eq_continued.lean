-- Prove2me | solution 1 for DirichletTransform.IsRegCarlsonRContinuation.eq_continued
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:14:47.491885+00:00
-- url     : https://prove2.me/submissions/47c1672a-847b-4386-aa0f-0ef698c0c181

module
public import Definitions.hex_9b.hex_60.Def_Carlson_R_Integral
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Theorems.hex_66.hex_3b.Thm_DirichletTransform_IsRegCarlsonRContinuation_eq
public import Theorems.hex_eb.hex_be.Thm_DirichletTransform_isRegCarlsonRContinuation_continued
public import Theorems.hex_15.hex_5b.Thm_DirichletTransform_IsRegCarlsonContinuation_eq


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
namespace IsRegCarlsonRContinuation
theorem _root_.solution {t : ℂ} {z : ι → ℂ}
    {G : (ι → ℂ) → ℂ} (hG : IsRegCarlsonRContinuation t z G)
    (hz : z ∈ carlsonRVariableDomain) :
    G = regCarlsonRContinued t z hz :=
  hG.eq (isRegCarlsonRContinuation_continued t hz)
end IsRegCarlsonRContinuation
end DirichletTransform
