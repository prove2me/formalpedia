-- Prove2me | Definitions.hex_00.hex_d5.Def_RNotes_PartIII_Chapter06_SillsCusp
-- name    : RNotes_PartIII_Chapter06_SillsCusp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:40:33.863011+00:00
-- url     : https://prove2.me/theorems/00d57465-c596-5e50-a423-760e0bec1a04
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.SillsCusp
-- statement:
--   Support module `RNotes.PartIII.Chapter06.SillsCusp` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.SillsCusp of the rnote repository at 10f18208.

import Definitions.hex_16.hex_53.Def_RNotes_PartIII_Chapter06_EtaCuspGeometry
import Definitions.hex_71.hex_f6.Def_RNotes_PartIII_Chapter06_EtaCuspThirdAssembly

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartIII.Chapter06.SillsCusp
open Complex
open EtaCuspGeometry EtaEuclideanArithmetic ZuckermanFiniteMultipliers

/-- The eta exponential prefactors cancel the rational matrix entries exactly. -/
theorem cusp_exponent {h H k : ℕ} (hk : 0 < k) (hh : h.Coprime k)
    (hH : h * H + 1 ≡ 0 [MOD k]) (z : ℂ) :
    (Real.pi : ℂ) * I * (phase H k (-(h : ℤ)) : ℂ) +
      (Real.pi : ℂ) * I * tau h k z / 12 - (Real.pi : ℂ) * I * dual H k z / 12 =
        (Real.pi : ℂ) * I * (dedekindPhase h k : ℂ) +
          (Real.pi : ℂ) * (z⁻¹ - z) / (12 * k) := by
  rw [cusp_phase hk hh hH]
  unfold tau dual
  push_cast
  simp only [div_eq_mul_inv]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- General Sills Eq.(3.10) for a normalized negative inverse H. All arithmetic,
Euclidean descent and root phases are proved; the sole analytic input is eta S. -/
theorem reciprocal_euler_cusp_of_S
    (hS : ∀ w : ℂ, 0 < w.im → EtaProductPhase.etaProduct (-1 / w) =
      EtaSPhase.sFactor w * EtaProductPhase.etaProduct w)
    {h H k : ℕ} (hk : 0 < k) (hh : h.Coprime k) (hHlt : H < k)
    (hH : h * H + 1 ≡ 0 [MOD k]) {z : ℂ} (hz : 0 < z.re) :
    (EtaProductPhase.eulerProduct (EtaProductPhase.q (tau h k z)))⁻¹ =
      omega h k * exp ((Real.pi : ℂ) * (z⁻¹ - z) / (12 * k)) * z ^ (1 / 2 : ℂ) *
        (EtaProductPhase.eulerProduct (EtaProductPhase.q (dual H k z)))⁻¹ := by
  have hη := etaProduct_cusp_of_S hS hk hh hHlt hH hz
  have hs : z ^ (1 / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (EtaCuspThird.re_pos_ne_zero hz))
  have hc : phaseFactor H k (-(h : ℤ)) * z ^ (1 / 2 : ℂ) *
      exp ((Real.pi : ℂ) * I * tau h k z / 12) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (exp_ne_zero _) hs) (exp_ne_zero _)
  have hp : exp ((Real.pi : ℂ) * I * dual H k z / 12) *
      EtaProductPhase.eulerProduct (EtaProductPhase.q (dual H k z)) =
      (phaseFactor H k (-(h : ℤ)) * z ^ (1 / 2 : ℂ) *
        exp ((Real.pi : ℂ) * I * tau h k z / 12)) *
          EtaProductPhase.eulerProduct (EtaProductPhase.q (tau h k z)) := by
    simpa only [EtaProductPhase.etaProduct, mul_assoc] using hη
  rw [EtaCuspThird.reciprocal_of_mul_eq hc hp]
  have he : phaseFactor H k (-(h : ℤ)) * exp ((Real.pi : ℂ) * I * tau h k z / 12) /
      exp ((Real.pi : ℂ) * I * dual H k z / 12) =
      omega h k * exp ((Real.pi : ℂ) * (z⁻¹ - z) / (12 * k)) := by
    rw [phaseFactor, omega, ← Complex.exp_add, ← Complex.exp_sub,
      cusp_exponent hk hh hH, Complex.exp_add]
  calc
    _ = (phaseFactor H k (-(h : ℤ)) * exp ((Real.pi : ℂ) * I * tau h k z / 12) /
      exp ((Real.pi : ℂ) * I * dual H k z / 12)) * z ^ (1 / 2 : ℂ) *
        (EtaProductPhase.eulerProduct (EtaProductPhase.q (dual H k z)))⁻¹ := by ring
    _ = _ := by rw [he]

theorem q_tau (h k : ℕ) (z : ℂ) : EtaProductPhase.q (tau h k z) =
    exp (2 * (Real.pi : ℂ) * I * h / k - 2 * (Real.pi : ℂ) * z / k) := by
  unfold EtaProductPhase.q tau
  congr 1
  simp only [div_eq_mul_inv]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem q_dual (H k : ℕ) (z : ℂ) : EtaProductPhase.q (dual H k z) =
    exp (2 * (Real.pi : ℂ) * I * H / k - 2 * (Real.pi : ℂ) / (k * z)) := by
  unfold EtaProductPhase.q dual
  congr 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The exact source exponential notation, on the complete right half-plane. -/
theorem reciprocal_euler_cusp_explicit_of_S
    (hS : ∀ w : ℂ, 0 < w.im → EtaProductPhase.etaProduct (-1 / w) =
      EtaSPhase.sFactor w * EtaProductPhase.etaProduct w)
    {h H k : ℕ} (hk : 0 < k) (hh : h.Coprime k) (hHlt : H < k)
    (hH : h * H + 1 ≡ 0 [MOD k]) {z : ℂ} (hz : 0 < z.re) :
    (EtaProductPhase.eulerProduct (exp (2 * (Real.pi : ℂ) * I * h / k - 2 * (Real.pi : ℂ) * z / k)))⁻¹ =
      omega h k * exp ((Real.pi : ℂ) * (z⁻¹ - z) / (12 * k)) * z ^ (1 / 2 : ℂ) *
        (EtaProductPhase.eulerProduct (exp (2 * (Real.pi : ℂ) * I * H / k - 2 * (Real.pi : ℂ) / (k * z))))⁻¹ := by
  simpa only [q_tau, q_dual] using reciprocal_euler_cusp_of_S hS hk hh hHlt hH hz

end RNotes.PartIII.Chapter06.SillsCusp


