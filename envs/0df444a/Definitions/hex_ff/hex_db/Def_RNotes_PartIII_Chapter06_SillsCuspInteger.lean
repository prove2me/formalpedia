-- Prove2me | Definitions.hex_ff.hex_db.Def_RNotes_PartIII_Chapter06_SillsCuspInteger
-- name    : RNotes_PartIII_Chapter06_SillsCuspInteger
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:41:05.56333+00:00
-- url     : https://prove2.me/theorems/ffdbbdd1-b469-54a4-b552-b23ed40718bc
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.SillsCuspInteger
-- statement:
--   Support module `RNotes.PartIII.Chapter06.SillsCuspInteger` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.SillsCuspInteger of the rnote repository at 10f18208.

import Definitions.hex_00.hex_d5.Def_RNotes_PartIII_Chapter06_SillsCusp
import Definitions.hex_0f.hex_df.Def_RNotes_PartIII_Chapter06_CuspRepresentative

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartIII.Chapter06.SillsCusp
open Complex ZuckermanFiniteMultipliers

/-- Sills Eq.(3.10) for every integer negative-inverse representative H,
including negative and non-normalized choices. The sole analytic input is eta S. -/
theorem reciprocal_euler_cusp_int_of_S
    (hS : ∀ w : ℂ, 0 < w.im → EtaProductPhase.etaProduct (-1 / w) =
      EtaSPhase.sFactor w * EtaProductPhase.etaProduct w)
    {h k : ℕ} (hk : 0 < k) (hh : h.Coprime k) {H : ℤ}
    (hH : (k : ℤ) ∣ (h : ℤ) * H + 1) {z : ℂ} (hz : 0 < z.re) :
    (EtaProductPhase.eulerProduct (exp (2 * (Real.pi : ℂ) * I * h / k - 2 * (Real.pi : ℂ) * z / k)))⁻¹ =
      omega h k * exp ((Real.pi : ℂ) * (z⁻¹ - z) / (12 * k)) * z ^ (1 / 2 : ℂ) *
        (EtaProductPhase.eulerProduct (exp (2 * (Real.pi : ℂ) * I * H / k - 2 * (Real.pi : ℂ) / (k * z))))⁻¹ := by
  have he := reciprocal_euler_cusp_explicit_of_S hS hk hh
    (CuspRepresentative.representative_lt hk H)
    (CuspRepresentative.representative_negative_inverse hk hH) hz
  rw [← CuspRepresentative.q_dual_representative hk H z] at he
  exact he

end RNotes.PartIII.Chapter06.SillsCusp


