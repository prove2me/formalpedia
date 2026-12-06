-- Prove2me | Definitions.hex_71.hex_f6.Def_RNotes_PartIII_Chapter06_EtaCuspThirdAssembly
-- name    : RNotes_PartIII_Chapter06_EtaCuspThirdAssembly
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:40:04.74895+00:00
-- url     : https://prove2.me/theorems/71f62f42-9004-57bf-ae38-143960d88f67
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.EtaCuspThirdAssembly
-- statement:
--   Support module `RNotes.PartIII.Chapter06.EtaCuspThirdAssembly` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.EtaCuspThirdAssembly of the rnote repository at 10f18208.

import Definitions.hex_c4.hex_9c.Def_RNotes_PartIII_Chapter06_EtaCuspThird

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartIII.Chapter06.EtaCuspThird
open Complex

/-- The word T S T^3 S fixes the exact eta phase at the rational cusp 1/3. -/
theorem eta_third_of_ST (f : ℂ → ℂ)
    (hS : ∀ w : ℂ, 0 < w.im → f (-1 / w) = EtaSPhase.sFactor w * f w)
    (hT : ∀ w : ℂ, f (w + 1) = EtaProductPhase.tFactor * f w)
    {z : ℂ} (hz : 0 < z.re) :
    f (dual z) = exp ((Real.pi : ℂ) * I / 12) * z ^ (1 / 2 : ℂ) * f (tau z) := by
  have h3 (w : ℂ) : f (w + 3) = EtaProductPhase.tFactor ^ 3 * f w := by
    rw [show w + 3 = ((w + 1) + 1) + 1 by ring, hT, hT, hT]
    ring
  have hp : EtaProductPhase.tFactor ^ 4 * exp (-(Real.pi : ℂ) * I / 4) =
      exp ((Real.pi : ℂ) * I / 12) := by
    rw [EtaProductPhase.tFactor, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    ring
  rw [← S_next_T hz, hT, hS _ (next_im_pos hz)]
  change EtaProductPhase.tFactor *
    (EtaSPhase.sFactor (next z) * f (-1 / tau z + 3)) = _
  rw [h3, hS _ (tau_im_pos hz)]
  calc
    _ = (EtaProductPhase.tFactor ^ 4 *
        (EtaSPhase.sFactor (next z) * EtaSPhase.sFactor (tau z))) * f (tau z) := by ring
    _ = (EtaProductPhase.tFactor ^ 4 *
        (exp (-(Real.pi : ℂ) * I / 4) * z ^ (1 / 2 : ℂ))) * f (tau z) := by
      rw [sFactor_product hz]
    _ = _ := by rw [← mul_assoc, hp]

/-- Reciprocal of a product identity; the Euler products may themselves vanish. -/
theorem reciprocal_of_mul_eq {a b c d : ℂ} (hc : c ≠ 0) (h : a * b = c * d) :
    d⁻¹ = c / a * b⁻¹ := by
  have hd : d = a * b / c := (eq_div_iff hc).mpr (by simpa [mul_comm] using h.symm)
  rw [hd, inv_div, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The exact exponent normalisation converting the eta multiplier to omega(1,3). -/
theorem third_exponent (z : ℂ) :
    (Real.pi : ℂ) * I / 12 + (Real.pi : ℂ) * I * tau z / 12 -
        (Real.pi : ℂ) * I * dual z / 12 =
      (Real.pi : ℂ) * I / 18 + (Real.pi : ℂ) * (z⁻¹ - z) / 36 := by
  dsimp [tau, dual]
  simp only [div_eq_mul_inv]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Sills Eq.(3.10), h=1 k=3 H=2, for the literal Euler partition product.
Its single producer is the preceding concrete eta-product transformation. -/
theorem reciprocal_euler_third {z : ℂ} (hz : 0 < z.re)
    (h : EtaProductPhase.etaProduct (dual z) =
      exp ((Real.pi : ℂ) * I / 12) * z ^ (1 / 2 : ℂ) * EtaProductPhase.etaProduct (tau z)) :
    (EtaProductPhase.eulerProduct (EtaProductPhase.q (tau z)))⁻¹ =
      exp ((Real.pi : ℂ) * I / 18) *
        exp ((Real.pi : ℂ) * (z⁻¹ - z) / 36) * z ^ (1 / 2 : ℂ) *
          (EtaProductPhase.eulerProduct (EtaProductPhase.q (dual z)))⁻¹ := by
  have hs : z ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (re_pos_ne_zero hz))
  have hc : exp ((Real.pi : ℂ) * I / 12) * z ^ (1 / 2 : ℂ) *
      exp ((Real.pi : ℂ) * I * tau z / 12) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (exp_ne_zero _) hs) (exp_ne_zero _)
  have h' : exp ((Real.pi : ℂ) * I * dual z / 12) *
      EtaProductPhase.eulerProduct (EtaProductPhase.q (dual z)) =
      (exp ((Real.pi : ℂ) * I / 12) * z ^ (1 / 2 : ℂ) *
        exp ((Real.pi : ℂ) * I * tau z / 12)) *
          EtaProductPhase.eulerProduct (EtaProductPhase.q (tau z)) := by
    simpa only [EtaProductPhase.etaProduct, mul_assoc] using h
  rw [reciprocal_of_mul_eq hc h']
  have he : exp ((Real.pi : ℂ) * I / 12) *
      exp ((Real.pi : ℂ) * I * tau z / 12) /
        exp ((Real.pi : ℂ) * I * dual z / 12) =
      exp ((Real.pi : ℂ) * I / 18) * exp ((Real.pi : ℂ) * (z⁻¹ - z) / 36) := by
    rw [← Complex.exp_add, ← Complex.exp_sub, third_exponent, Complex.exp_add]
  calc
    _ = (exp ((Real.pi : ℂ) * I / 12) *
      exp ((Real.pi : ℂ) * I * tau z / 12) /
        exp ((Real.pi : ℂ) * I * dual z / 12)) * z ^ (1 / 2 : ℂ) *
          (EtaProductPhase.eulerProduct (EtaProductPhase.q (dual z)))⁻¹ := by ring
    _ = _ := by rw [he]

/-- Input q-parameter in the source's explicit h=1,k=3 notation. -/
theorem q_tau (z : ℂ) : EtaProductPhase.q (tau z) =
    exp (2 * (Real.pi : ℂ) * I / 3 - 2 * (Real.pi : ℂ) * z / 3) := by
  unfold EtaProductPhase.q tau
  congr 1
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Transformed q-parameter in the source's explicit H=2,k=3 notation. -/
theorem q_dual (z : ℂ) : EtaProductPhase.q (dual z) =
    exp (4 * (Real.pi : ℂ) * I / 3 - 2 * (Real.pi : ℂ) / (3 * z)) := by
  unfold EtaProductPhase.q dual
  congr 1
  simp only [div_eq_mul_inv]
  ring_nf
  simp only [Complex.I_sq]
  ring

end RNotes.PartIII.Chapter06.EtaCuspThird


