-- Prove2me | Definitions.hex_d6.hex_94.Def_RNotes_PartIII_Chapter06_SillsCuspGeneral
-- name    : RNotes_PartIII_Chapter06_SillsCuspGeneral
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:41:52.74082+00:00
-- url     : https://prove2.me/theorems/d6949a4c-13b9-51ae-979d-337281728460
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.SillsCuspGeneral
-- statement:
--   Support module `RNotes.PartIII.Chapter06.SillsCuspGeneral` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.SillsCuspGeneral of the rnote repository at 10f18208.

import Definitions.hex_12.hex_63.Def_RNotes_PartIII_Chapter06_EtaSTTransform
import Definitions.hex_ff.hex_db.Def_RNotes_PartIII_Chapter06_SillsCuspInteger

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
Actual-eta/Euler production adapter: NOT COMPILED locally.
All finite arithmetic, Euclidean induction and principal-root phases are
checked in the imported helper sources. The actual eta S producer is the
preceding candidate lifted from existing643 eta24_S, whose project gate is
still pending. No source entry or coefficient-identity closure is claimed.
-/
namespace RNotes.PartIII.Chapter06.SillsCuspGeneral
open Complex UpperHalfPlane
open Entry_6_4_3_Period ZuckermanFiniteMultipliers

/-- Actual eta multiplier for every normalized integral determinant-one matrix. -/
theorem eta_normalized_matrix {a c : ℕ} {b d : ℤ} (hc : 0 < c) (hac : a < c)
    (hdet : (a : ℤ) * d - b * c = 1) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    ModularForm.eta (EtaSCocycle.mobius a b c d z) =
      EtaEuclideanArithmetic.phaseFactor a c d * EtaSPhase.sFactor ((c : ℂ) * z + d) * ModularForm.eta z := by
  have hS : ∀ w : ℂ, 0 < w.im → EtaProductPhase.etaProduct (-1 / w) =
      EtaSPhase.sFactor w * EtaProductPhase.etaProduct w := by
    intro w hw
    simpa only [← EtaSTTransform.eta_eq_etaProduct, EtaSPhase.sFactor] using EtaSTTransform.eta_S hw
  simpa only [← EtaSTTransform.eta_eq_etaProduct] using
    EtaEuclideanArithmetic.etaProduct_normalized_of_S hS hc hac hdet hz

/-- Sills3.10 with a normalized nonnegative representative H of the negative inverse. -/
theorem partitionEuler_cusp {h H k : ℕ} (hk : 0 < k) (hh : h.Coprime k) (hHlt : H < k)
    (hH : h * H + 1 ≡ 0 [MOD k]) {z : ℂ} (hz : 0 < z.re) :
    (eulerDisk643 (exp (2 * (Real.pi : ℂ) * Complex.I * h / k - 2 * (Real.pi : ℂ) * z / k)))⁻¹ =
      omega h k * exp ((Real.pi : ℂ) * (z⁻¹ - z) / (12 * k)) * z ^ (1 / 2 : ℂ) *
        (eulerDisk643 (exp (2 * (Real.pi : ℂ) * Complex.I * H / k - 2 * (Real.pi : ℂ) / (k * z))))⁻¹ := by
  apply SillsCusp.reciprocal_euler_cusp_explicit_of_S ?_ hk hh hHlt hH hz
  intro w hw
  simpa only [← EtaSTTransform.eta_eq_etaProduct, EtaSPhase.sFactor] using EtaSTTransform.eta_S hw

/-- A valid normalized source inverse H exists for every positive coprime denominator. -/
theorem exists_partitionEuler_cusp {h k : ℕ} (hk : 0 < k) (hh : h.Coprime k) :
    ∃ H : ℕ, H < k ∧ h * H + 1 ≡ 0 [MOD k] ∧ ∀ z : ℂ, 0 < z.re →
      (eulerDisk643 (exp (2 * (Real.pi : ℂ) * Complex.I * h / k - 2 * (Real.pi : ℂ) * z / k)))⁻¹ =
        omega h k * exp ((Real.pi : ℂ) * (z⁻¹ - z) / (12 * k)) * z ^ (1 / 2 : ℂ) *
          (eulerDisk643 (exp (2 * (Real.pi : ℂ) * Complex.I * H / k - 2 * (Real.pi : ℂ) / (k * z))))⁻¹ := by
  obtain ⟨H, hlt, hH⟩ := DedekindResidues.exists_negative_inverse_residue hk hh
  exact ⟨H, hlt, hH, fun z hz => partitionEuler_cusp hk hh hlt hH hz⟩

/-- The source Euler formula for arbitrary integer H, with no representative restriction. -/
theorem partitionEuler_cusp_int {h k : ℕ} (hk : 0 < k) (hh : h.Coprime k) {H : ℤ}
    (hH : (k : ℤ) ∣ (h : ℤ) * H + 1) {z : ℂ} (hz : 0 < z.re) :
    (eulerDisk643 (exp (2 * (Real.pi : ℂ) * Complex.I * h / k - 2 * (Real.pi : ℂ) * z / k)))⁻¹ =
      omega h k * exp ((Real.pi : ℂ) * (z⁻¹ - z) / (12 * k)) * z ^ (1 / 2 : ℂ) *
        (eulerDisk643 (exp (2 * (Real.pi : ℂ) * Complex.I * H / k - 2 * (Real.pi : ℂ) / (k * z))))⁻¹ := by
  apply SillsCusp.reciprocal_euler_cusp_int_of_S ?_ hk hh hH hz
  intro w hw
  simpa only [← EtaSTTransform.eta_eq_etaProduct, EtaSPhase.sFactor] using EtaSTTransform.eta_S hw

end RNotes.PartIII.Chapter06.SillsCuspGeneral


