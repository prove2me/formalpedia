-- Prove2me | solution 1 for DirichletTransform.carlsonPartialDeriv_regCarlsonRIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:04:42.068053+00:00
-- url     : https://prove2.me/submissions/a2ee8faf-d32d-4ec8-b7fe-a3225a71abef

module
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Theorems.hex_3d.hex_a7.Thm_DirichletTransform_hasDerivAt_regCarlsonRIntegral_update

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    (t : ℂ) {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent)
    (hz : z ∈ carlsonRVariableDomain) (i : ι) :
    carlsonPartialDeriv i (regCarlsonRIntegral t b) z =
      t * b i * regCarlsonRIntegral (t - 1) (addDirichletUnit b i) z := by
  rw [carlsonPartialDeriv]
  exact (hasDerivAt_regCarlsonRIntegral_update t hb hz i).deriv
end DirichletTransform
