-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_carlsonAssociatedRecurrenceResidual_exponent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:58:26.351151+00:00
-- url     : https://prove2.me/submissions/768afebe-a693-4912-b2e8-6c982fb6fe72

module
public import Definitions.hex_ff.hex_cc.Def_Carlson_R_Recurrence_Coefficients
public import Definitions.hex_80.hex_13.Def_Carlson_R_RayKernel
public import Definitions.hex_f0.hex_b8.Def_Carlson_R_Exponent
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Definitions.hex_3f.hex_97.Def_Carlson_R_AssociatedRecurrence
public import Theorems.hex_47.hex_96.Thm_DirichletTransform_analyticAt_carlsonAssociatedRecurrencePolynomial_eval
public import Theorems.hex_1f.hex_bb.Thm_DirichletTransform_analyticOnNhd_regCarlsonRIntegral_exponent


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    AnalyticOnNhd ℂ (fun a ↦ carlsonAssociatedRecurrenceResidual a b z) Set.univ := by
  intro a _
  unfold carlsonAssociatedRecurrenceResidual
  apply Finset.analyticAt_fun_sum
  intro n _
  have hc := analyticAt_carlsonAssociatedRecurrencePolynomial_eval
    (a := fun w : ℂ ↦ w) (a' := fun w : ℂ ↦ (∑ i, b i) - w)
    (b := fun _ : ℂ ↦ b) (x := a) analyticAt_id
    (analyticAt_const.sub analyticAt_id) (fun _ ↦ analyticAt_const) n z
  have hr : AnalyticAt ℂ (fun w ↦ regCarlsonRIntegral w b z) (-a - n) :=
    analyticOnNhd_regCarlsonRIntegral_exponent hb hz _ (Set.mem_univ _)
  have hs : AnalyticAt ℂ (fun w : ℂ ↦ -w - n) a :=
    analyticAt_id.neg.sub analyticAt_const
  exact hc.mul (hr.comp_of_eq hs rfl)
end DirichletTransform
