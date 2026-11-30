-- Prove2me | solution 1 for DirichletTransform.hasDerivAt_regCarlsonRIntegral_L
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:21:32.211912+00:00
-- url     : https://prove2.me/submissions/fa29ce21-8a04-4bbf-8d1b-4ecf689c758e

module
public import Definitions.hex_f0.hex_b8.Def_Carlson_R_Exponent
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
public import Theorems.hex_8f.hex_ba.Thm_DirichletTransform_hasDerivAt_regCarlsonRIntegral_exponent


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
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    HasDerivAt (fun s => regCarlsonRIntegral s b z) (regCarlsonLIntegral t b z) t :=
  hasDerivAt_regCarlsonRIntegral_exponent t hb hz
end DirichletTransform
