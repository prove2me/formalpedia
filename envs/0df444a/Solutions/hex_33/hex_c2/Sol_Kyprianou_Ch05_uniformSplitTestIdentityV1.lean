-- Prove2me | solution 1 for Kyprianou.Ch05.uniformSplitTestIdentityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:03:31.462083+00:00
-- url     : https://prove2.me/submissions/ea24ed7d-accd-49cc-9103-2d86b48b9994

import Theorems.hex_21.hex_0a.Thm_Kyprianou_Ch05_uniformSplitAverageBoundedContinuousV1
import Theorems.hex_2c.hex_34.Thm_Kyprianou_Ch05_uniformSplitKernelAverageV1
import Mathlib
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Kyprianou.Ch05
open scoped BoundedContinuousFunction
/-- Compare the original pair and the uniform split after averaging. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (V W Z : Omega → Real)
    (Pi : Measure Real) [SigmaFinite Pi]
    (d mu : Real)
    (hMoment : (∫⁻ v in Ioi (0 : Real), ENNReal.ofReal v ∂Pi) < ⊤)
    (hPair : ∀ f : Real × Real → Real, IsBoundedContinuousTest f →
      (∫ w, f (V w,W w) ∂P) = d / mu * f (0,0) +
        (1 / mu) * (∫ y in Ici (0 : Real), ∫ z in Ioi y, f (z-y,y) ∂Pi ∂volume))
    (hJump : ∀ g : Real → Real, Continuous g →
      (∃ M : Real, 0 ≤ M ∧ ∀ z, |g z| ≤ M) →
      (∫ w, g (Z w) ∂P) = d / mu * g 0 +
        (1 / mu) * (∫ y in Ici (0 : Real), ∫ z in Ioi y, g z ∂Pi ∂volume))
    (f : Real × Real → Real) (hf : IsBoundedContinuousTest f) :
    (∫ w, f (V w,W w) ∂P) =
      ∫ w, (∫ r in Icc (0 : Real) 1, f ((1-r)*Z w,r*Z w) ∂volume) ∂P := by
  let g : Real → Real := fun v =>
    ∫ r in Icc (0 : Real) 1, f ((1-r)*v,r*v) ∂volume
  have hg := uniformSplitAverageBoundedContinuousV1 f hf
  have hzero : g 0 = f (0,0) := by
    simp [g, integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc]
  have hker := uniformSplitKernelAverageV1 Pi hMoment f hf
  change (∫ w, f (V w,W w) ∂P) = ∫ w, g (Z w) ∂P
  rw [hPair f hf, hJump g hg.1 hg.2, hzero]
  exact congrArg (fun x : Real => d / mu * f (0,0) + (1 / mu) * x) hker
