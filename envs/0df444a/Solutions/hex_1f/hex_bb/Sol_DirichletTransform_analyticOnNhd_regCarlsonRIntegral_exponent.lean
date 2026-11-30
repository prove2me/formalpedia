-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_regCarlsonRIntegral_exponent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:21:00.444178+00:00
-- url     : https://prove2.me/submissions/3c5c1a8c-517d-4b2d-858c-5a0ecefbc4d2

module
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_f0.hex_b8.Def_Carlson_R_Exponent
public import Theorems.hex_8f.hex_ba.Thm_DirichletTransform_hasDerivAt_regCarlsonRIntegral_exponent

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    AnalyticOnNhd ℂ (fun t ↦ regCarlsonRIntegral t b z) Set.univ := by
  intro t _
  rw [analyticAt_iff_eventually_differentiableAt]
  exact Filter.Eventually.of_forall fun s ↦
    (hasDerivAt_regCarlsonRIntegral_exponent s hb hz).differentiableAt
end DirichletTransform
