-- Prove2me | Definitions.hex_12.hex_63.Def_RNotes_PartIII_Chapter06_EtaSTTransform
-- name    : RNotes_PartIII_Chapter06_EtaSTTransform
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:42:43.861488+00:00
-- url     : https://prove2.me/theorems/1263d273-255e-5cbb-b0f6-598b07cb7881
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.EtaSTTransform
-- statement:
--   Support module `RNotes.PartIII.Chapter06.EtaSTTransform` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.EtaSTTransform of the rnote repository at 70aab5fc.

import Definitions.hex_be.hex_7e.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_EtaTransform
import Definitions.hex_b2.hex_7f.Def_RNotes_PartIII_Chapter06_EtaProductPhase

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
Production adapter: NOT COMPILED in the bounded sandbox.
Exact existing producers: rnote main 76bd3dc822b37d1dc6e6160e3335f01d5541e036;
Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365.
The imported eta24_S is the existing proved theorem, not a new assumption.
No full eta S transformation is assumed; its phase is recovered at z = i.
-/
namespace RNotes.PartIII.Chapter06.EtaSTTransform
open UpperHalfPlane Complex
open Entry_6_4_3_Period

/-- Definitional identification with the exact pinned Mathlib product. -/
theorem eta_eq_etaProduct (z : ℂ) : ModularForm.eta z = EtaProductPhase.etaProduct z := by
  rw [EtaProductPhase.etaProduct_eq_pinned_definition]
  simp [ModularForm.eta, ModularForm.eta_q, Function.Periodic.qParam]

/-- The full eta S phase recovered from the existing eta24 theorem at its fixed point i. -/
theorem eta_S {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    ModularForm.eta (-1 / z) = (-Complex.I * z) ^ (1 / 2 : ℂ) * ModularForm.eta z := by
  change ModularForm.eta (-1 / z) = EtaSPhase.sFactor z * ModularForm.eta z
  apply EtaSPhase.S_of_twentyfourth ModularForm.eta
  · intro w hw
    exact (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hw).continuousAt.continuousWithinAt
  · intro w hw
    exact ModularForm.eta_ne_zero hw
  · intro w hw
    simpa only [eta24, S643] using eta24_S hw
  · exact hz

/-- Exact eta T multiplier, obtained from the defining product for every complex z. -/
theorem eta_T (z : ℂ) :
    ModularForm.eta (z + 1) = exp ((Real.pi : ℂ) * Complex.I / 12) * ModularForm.eta z := by
  rw [eta_eq_etaProduct, eta_eq_etaProduct]
  exact EtaProductPhase.etaProduct_T z

/-- Eta quotient form of the overpartition Euler product; exponential prefactors cancel. -/
theorem etaQuotient_eq_eulerQuotient (z : ℂ) :
    ModularForm.eta (2 * z) / ModularForm.eta z ^ 2 =
      eulerDisk643 (q643 z ^ 2) / eulerDisk643 (q643 z) ^ 2 := by
  rw [eta_eq_etaProduct, eta_eq_etaProduct]
  exact EtaProductPhase.etaQuotient_eq_eulerQuotient z

/-- Concrete cusp-zero inversion of the overpartition Euler quotient, preserving
its principal half-power. General rational cusps are not asserted here. -/
theorem eulerQuotient_cusp_zero {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    eulerDisk643 (q643 z ^ 2) / eulerDisk643 (q643 z) ^ 2 =
      ((-Complex.I * z) / (-Complex.I * (2 * z)) ^ (1 / 2 : ℂ)) *
        (ModularForm.eta (-1 / (2 * z)) / ModularForm.eta (-1 / z) ^ 2) := by
  rw [← etaQuotient_eq_eulerQuotient]
  have h := EtaProductPhase.quotient_inversion_of_S ModularForm.eta
    (fun w hw => eta_S hw) hz
  rw [← EtaSPhase.sFactor_sq z]
  simpa only [EtaSPhase.sFactor] using h

end RNotes.PartIII.Chapter06.EtaSTTransform


