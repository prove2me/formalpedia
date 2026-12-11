-- Prove2me | Definitions.hex_fe.hex_f2.Def_RNotes_PartIII_Chapter06_EtaCubePhase
-- name    : RNotes_PartIII_Chapter06_EtaCubePhase
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T20:19:06.23212+00:00
-- url     : https://prove2.me/theorems/fef29f9c-9ba6-5cb0-8368-5e45b4916bb9
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.EtaCubePhase
-- statement:
--   Support module `RNotes.PartIII.Chapter06.EtaCubePhase` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.EtaCubePhase of the rnote repository at 0b235231.

import Definitions.hex_dc.hex_f3.Def_RNotes_PartIII_Chapter06_EtaSPhase

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
Source-only candidate. NO Lean check has been run on this file.
Reuse the checked positive-power rigidity theorem and principal-factor
geometry from RNOTE-66-ETA-PHASE-r2. Do not cancel a complex cube directly.
The new step is the exponent-three interface used by the theta derivative.
-/

namespace RNotes.PartIII.Chapter06.EtaSPhase
open Complex Set

/-- A cubic S law determines the full principal S law on the upper half plane.
Continuity and nonvanishing fix the root-of-unity phase at the S-fixed point i.
No evaluation, or positivity claim, for f(i) is required. -/
theorem S_of_cube (f : ℂ → ℂ)
    (hf : ContinuousOn f {z : ℂ | 0 < z.im})
    (hfn : ∀ z, 0 < z.im → f z ≠ 0)
    (hS : ∀ z, 0 < z.im →
      f (-1 / z) ^ 3 = sFactor z ^ 3 * f z ^ 3)
    {z : ℂ} (hz : 0 < z.im) : f (-1 / z) = sFactor z * f z := by
  have hcomp : ContinuousOn (fun z : ℂ => f (-1 / z)) {z : ℂ | 0 < z.im} :=
    hf.comp inversion_continuousOn (fun _ hw => inversion_im_pos hw)
  have heq := EtaPhaseLift.normalized_power_eqOn
    (convex_halfSpace_im_gt 0).isPreconnected 3 (by decide)
    (fun z : ℂ => f (-1 / z)) (fun z => sFactor z * f z)
    hcomp (sFactor_continuousOn.mul hf)
    (fun w hw => mul_ne_zero (sFactor_ne_zero hw) (hfn w hw))
    (fun w hw => by rw [mul_pow]; exact hS w hw)
    (x₀ := I) (by simp)
    (by
      change f (-1 / I) = sFactor I * f I
      rw [sFactor_I, one_mul]
      congr 1
      norm_num)
  exact heq hz

end RNotes.PartIII.Chapter06.EtaSPhase


