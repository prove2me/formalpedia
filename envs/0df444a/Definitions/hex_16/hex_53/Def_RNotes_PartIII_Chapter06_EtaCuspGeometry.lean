-- Prove2me | Definitions.hex_16.hex_53.Def_RNotes_PartIII_Chapter06_EtaCuspGeometry
-- name    : RNotes_PartIII_Chapter06_EtaCuspGeometry
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:39:55.949384+00:00
-- url     : https://prove2.me/theorems/165315a3-4eb2-527e-97ce-f0aa5293a542
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.EtaCuspGeometry
-- statement:
--   Support module `RNotes.PartIII.Chapter06.EtaCuspGeometry` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 8 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.EtaCuspGeometry of the rnote repository at 10f18208.

import Definitions.hex_06.hex_77.Def_RNotes_PartIII_Chapter06_EtaNormalizedMatrix

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartIII.Chapter06.EtaCuspGeometry
open Complex
open EtaSCocycle EtaEuclideanArithmetic DedekindResidues

noncomputable def tau (h k : ℕ) (z : ℂ) : ℂ := ((h : ℂ) + I * z) / k
noncomputable def dual (H k : ℕ) (z : ℂ) : ℂ := ((H : ℂ) + I / z) / k

theorem tau_im_pos {h k : ℕ} (hk : 0 < k) {z : ℂ} (hz : 0 < z.re) :
    0 < (tau h k z).im := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  simpa [tau] using div_pos hz hkR

theorem cusp_det {h H k : ℕ} (hH : h * H + 1 ≡ 0 [MOD k]) :
    (H : ℤ) * (-(h : ℤ)) - (-((h * H + 1) / k : ℕ) : ℤ) * k = 1 := by
  have he := Nat.div_mul_cancel (Nat.modEq_zero_iff_dvd.mp hH)
  have heZ : (((h * H + 1) / k : ℕ) : ℤ) * k = h * H + 1 := by exact_mod_cast he
  nlinarith only [heZ]

theorem mobius_tau {h H k : ℕ} (hk : 0 < k) (hH : h * H + 1 ≡ 0 [MOD k])
    {z : ℂ} (hz : 0 < z.re) :
    mobius H (-((h * H + 1) / k : ℕ) : ℤ) k (-(h : ℤ)) (tau h k z) = dual H k z := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hz0 := EtaCuspThird.re_pos_ne_zero hz
  have hrel : (((h * H + 1) / k : ℕ) : ℂ) * k = h * H + 1 := by
    exact_mod_cast Nat.div_mul_cancel (Nat.modEq_zero_iff_dvd.mp hH)
  have hden : (k : ℂ) * tau h k z + (-(h : ℤ)) = I * z := by
    unfold tau
    push_cast
    field_simp <;> ring
  unfold mobius
  simp only [Complex.ofReal_natCast, Complex.ofReal_intCast, Complex.ofReal_neg,
    Int.cast_neg, Int.cast_natCast] at hden ⊢
  rw [hden]
  unfold tau dual
  push_cast
  field_simp [hk0, hz0, I_ne_zero]
  ring_nf
  simp only [Complex.I_sq]
  ring_nf at hrel
  linear_combination -hrel

/-- The source positive-z square root is exactly the normalized matrix root. -/
theorem cusp_sFactor {h k : ℕ} (hk : 0 < k) (z : ℂ) :
    EtaSPhase.sFactor ((k : ℂ) * tau h k z + (-(h : ℤ))) = z ^ (1 / 2 : ℂ) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have he : (k : ℂ) * tau h k z + (-(h : ℤ)) = I * z := by
    unfold tau
    push_cast
    field_simp <;> ring
  rw [he]
  simp [EtaSPhase.sFactor, ← mul_assoc]

/-- The normalized matrix phase in the source's negative-inverse convention. -/
theorem cusp_phase {h H k : ℕ} (hk : 0 < k) (hh : h.Coprime k)
    (hH : h * H + 1 ≡ 0 [MOD k]) :
    phase H k (-(h : ℤ)) = ((H : ℝ) - h) / (12 * k) + ZuckermanFiniteMultipliers.dedekindPhase h k := by
  unfold phase
  rw [dedekindPhase_negative_inverse hk hh hH]
  push_cast
  ring

/-- The source eta transformation at every normalized coprime rational cusp. -/
theorem etaProduct_cusp_of_S
    (hS : ∀ w : ℂ, 0 < w.im → EtaProductPhase.etaProduct (-1 / w) =
      EtaSPhase.sFactor w * EtaProductPhase.etaProduct w)
    {h H k : ℕ} (hk : 0 < k) (hh : h.Coprime k) (hHlt : H < k)
    (hH : h * H + 1 ≡ 0 [MOD k]) {z : ℂ} (hz : 0 < z.re) :
    EtaProductPhase.etaProduct (dual H k z) =
      phaseFactor H k (-(h : ℤ)) * z ^ (1 / 2 : ℂ) * EtaProductPhase.etaProduct (tau h k z) := by
  have he := etaProduct_normalized_of_S hS hk hHlt (cusp_det hH)
    (z := tau h k z) (tau_im_pos (h := h) hk hz)
  have hm := mobius_tau hk hH hz
  have hs := cusp_sFactor (h := h) hk z
  push_cast at hm hs he
  rw [hm, hs] at he
  exact he

end RNotes.PartIII.Chapter06.EtaCuspGeometry


