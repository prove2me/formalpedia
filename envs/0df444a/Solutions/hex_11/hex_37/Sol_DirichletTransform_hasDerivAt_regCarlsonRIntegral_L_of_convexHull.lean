-- Prove2me | solution 1 for DirichletTransform.hasDerivAt_regCarlsonRIntegral_L_of_convexHull
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:48:10.206264+00:00
-- url     : https://prove2.me/submissions/1b03d938-bc63-4e3b-ad1c-f6468b727101

module
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_2c.hex_52.Def_Carlson_R_SlitIntegral
public import Definitions.hex_67.hex_06.Def_Carlson_L_SlitIntegral
public import Theorems.hex_c6.hex_fd.Thm_DirichletTransform_regCarlsonLSlit_eq_integral_of_convexHull
public import Theorems.hex_72.hex_17.Thm_DirichletTransform_hasDerivAt_regCarlsonRSlit_L
public import Theorems.hex_4c.hex_38.Thm_DirichletTransform_regCarlsonRSlit_eq_integral_of_convexHull


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : convexHull ℝ (Set.range z) ⊆ slitPlane) :
    HasDerivAt (fun s => regCarlsonRIntegral s b z) (regCarlsonLIntegral t b z) t := by
  have heq : (fun s => regCarlsonRIntegral s b z) = (fun s => regCarlsonRSlit s b z) :=
    funext fun s => (regCarlsonRSlit_eq_integral_of_convexHull s hb hz).symm
  rw [heq, ← regCarlsonLSlit_eq_integral_of_convexHull t hb hz]
  exact hasDerivAt_regCarlsonRSlit_L t b
    (fun i => hz (subset_convexHull ℝ (Set.range z) ⟨i, rfl⟩))
end DirichletTransform
