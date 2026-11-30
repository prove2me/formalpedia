-- Prove2me | solution 1 for DirichletTransform.IsRegCarlsonContinuation.eq_regCarlsonLContinued
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:39:00.126974+00:00
-- url     : https://prove2.me/submissions/408e53b8-6f29-45a0-b62e-4fd30821919a

module
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
public import Definitions.hex_67.hex_14.Def_Carlson_R_JointParameter
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Theorems.hex_52.hex_f4.Thm_DirichletTransform_isRegCarlsonLContinuation_continued
public import Theorems.hex_15.hex_5b.Thm_DirichletTransform_IsRegCarlsonContinuation_eq
public import Theorems.hex_66.hex_3b.Thm_DirichletTransform_IsRegCarlsonRContinuation_eq


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
namespace IsRegCarlsonContinuation
theorem _root_.solution {t : ℂ} {z : ι → ℂ}
    {G : (ι → ℂ) → ℂ} (hG : IsRegCarlsonContinuation (carlsonLKernel t) z G)
    (hz : z ∈ carlsonRVariableDomain) : G = regCarlsonLContinued t z hz :=
  hG.eq (isRegCarlsonLContinuation_continued t hz)
end IsRegCarlsonContinuation
end DirichletTransform
