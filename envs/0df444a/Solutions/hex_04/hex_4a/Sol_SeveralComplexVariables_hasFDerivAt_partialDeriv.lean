-- Prove2me | solution 1 for SeveralComplexVariables.hasFDerivAt_partialDeriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:14:44.045818+00:00
-- url     : https://prove2.me/submissions/c9daedc3-4b60-4e98-a4a9-80af14f7c369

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
variable [CompleteSpace F]
namespace SeveralComplexVariables
theorem _root_.solution {U : Set (ι → ℂ)} {f : (ι → ℂ) → F}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsOpen U) {z : ι → ℂ} (hz : z ∈ U) (i : ι) :
    HasFDerivAt (partialDeriv i f)
      ((ContinuousLinearMap.apply ℂ F (Pi.single i 1)).comp
        (fderiv ℂ (fderiv ℂ f) z)) z := by
  have H := (ContinuousLinearMap.apply ℂ F (Pi.single i (1 : ℂ))).hasFDerivAt.comp z
    (hf z hz).fderiv.differentiableAt.hasFDerivAt
  apply H.congr_of_eventuallyEq
  filter_upwards [hU.eventually_mem hz] with w hw
  exact partialDeriv_eq_fderiv (hf w hw).differentiableAt i
end SeveralComplexVariables
