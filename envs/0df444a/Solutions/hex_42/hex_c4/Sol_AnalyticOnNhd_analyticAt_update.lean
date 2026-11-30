-- Prove2me | solution 1 for AnalyticOnNhd.analyticAt_update
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:58:18.210228+00:00
-- url     : https://prove2.me/submissions/a1556344-526e-4e44-a6d4-379ad8f0055b

module
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
namespace SeveralComplexVariables
namespace _root_.AnalyticOnNhd
theorem _root_.solution {U : Set (ι → ℂ)} {f : (ι → ℂ) → F}
    (hf : AnalyticOnNhd ℂ f U) {z : ι → ℂ} (hz : z ∈ U) (i : ι) :
    AnalyticAt ℂ (fun w => f (update z i w)) (z i) := by
  have hu : AnalyticAt ℂ (update z i) (z i) :=
    analyticAt_iff_eventually_differentiableAt.mpr
      (Eventually.of_forall fun w => (hasDerivAt_update z i w).differentiableAt)
  exact (hf z hz).comp_of_eq hu (update_eq_self i z)
end _root_.AnalyticOnNhd
end SeveralComplexVariables
