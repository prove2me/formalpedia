-- Prove2me | Definitions.hex_c5.hex_a6.Def_RNotes_PartIII_Chapter06_EtaCubeActual
-- name    : RNotes_PartIII_Chapter06_EtaCubeActual
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T20:21:07.193383+00:00
-- url     : https://prove2.me/theorems/c5a6e6cb-f2a4-5903-81a9-884cc65a2619
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.EtaCubeActual
-- statement:
--   Support module `RNotes.PartIII.Chapter06.EtaCubeActual` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.EtaCubeActual of the rnote repository at 0b235231.

import Definitions.hex_fe.hex_f2.Def_RNotes_PartIII_Chapter06_EtaCubePhase
import Definitions.hex_84.hex_4b.Def_RNotes_PartIII_Chapter06_EtaEulerCubeAdapter
import Mathlib.NumberTheory.ModularForms.DedekindEta

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
Source-only actual-definition assembly. NO Lean or dependency-closure check
has been run on this file or its EtaEulerCubeAdapter prerequisite.

Intended module names are recorded in README.md. This assembly reuses the
theta derivative's cube producer, not eta24_S, E2's S transform, or an assumed
eta-S law. Pinned Mathlib supplies eta's analytic/nonvanishing prerequisites.
-/

namespace RNotes.PartIII.Chapter06.EtaCubeActual
open Complex Set
open EtaProductPhase EtaThetaDerivative

/-- Exact Mathlib eta/product interface, extracted from the older eta24 adapter
to avoid importing that alternative transformation route. -/
theorem modularEta_eq_etaProduct (z : ℂ) :
    ModularForm.eta z = etaProduct z := by
  rw [etaProduct_eq_pinned_definition]
  simp [ModularForm.eta, ModularForm.eta_q, Function.Periodic.qParam]

theorem etaProduct_continuousOn :
    ContinuousOn etaProduct {z : ℂ | 0 < z.im} := by
  have heta : etaProduct = ModularForm.eta :=
    funext (fun z => (modularEta_eq_etaProduct z).symm)
  rw [heta]
  intro z hz
  exact (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).continuousAt.continuousWithinAt

theorem etaProduct_ne_zero {z : ℂ} (hz : 0 < z.im) : etaProduct z ≠ 0 := by
  rw [← modularEta_eq_etaProduct]
  exact ModularForm.eta_ne_zero hz

/-- Concrete cubic S law from K=(2*pi*i)*etaProduct^3 and the theta S law.
The only canceled quantity is the nonzero constant 2*pi*i. -/
theorem etaProduct_cube_S {z : ℂ} (hz : 0 < z.im) :
    etaProduct (-1 / z) ^ 3 = EtaSPhase.sFactor z ^ 3 * etaProduct z ^ 3 := by
  have hc : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    apply mul_ne_zero _ I_ne_zero
    apply mul_ne_zero (by norm_num)
    exact_mod_cast Real.pi_ne_zero
  apply mul_left_cancel₀ hc
  calc
    (2 * (Real.pi : ℂ) * I) * etaProduct (-1 / z) ^ 3 =
        derivativeKernel (-1 / z) :=
      (derivativeKernel_eq_etaProduct_cube (EtaSPhase.inversion_im_pos hz)).symm
    _ = EtaSPhase.sFactor z ^ 3 * derivativeKernel z := by
      simpa only [EtaSPhase.sFactor] using derivativeKernel_S hz
    _ = (2 * (Real.pi : ℂ) * I) *
        (EtaSPhase.sFactor z ^ 3 * etaProduct z ^ 3) := by
      rw [derivativeKernel_eq_etaProduct_cube hz]
      ring

/-- The product S law, assembled without a modularity premise.
This is an uncompiled candidate until all imports and axioms are checked. -/
theorem etaProduct_S {z : ℂ} (hz : 0 < z.im) :
    etaProduct (-1 / z) = EtaSPhase.sFactor z * etaProduct z :=
  EtaSPhase.S_of_cube etaProduct etaProduct_continuousOn
    (fun _ hw => etaProduct_ne_zero hw) (fun _ hw => etaProduct_cube_S hw) hz

/-- Actual Mathlib eta endpoint. No additional hypothesis beyond Im(z)>0.
This declaration is NOT claimed as kernel-verified. -/
theorem modularEta_S {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    ModularForm.eta (-1 / z) = (-I * z) ^ (1 / 2 : ℂ) * ModularForm.eta z := by
  rw [modularEta_eq_etaProduct, modularEta_eq_etaProduct]
  exact etaProduct_S hz

end RNotes.PartIII.Chapter06.EtaCubeActual


