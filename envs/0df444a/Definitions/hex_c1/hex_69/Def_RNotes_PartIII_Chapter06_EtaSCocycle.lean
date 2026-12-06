-- Prove2me | Definitions.hex_c1.hex_69.Def_RNotes_PartIII_Chapter06_EtaSCocycle
-- name    : RNotes_PartIII_Chapter06_EtaSCocycle
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:02:56.721564+00:00
-- url     : https://prove2.me/theorems/c1697d90-7e8c-5cec-9ee7-6077cfc01ae8
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.EtaSCocycle
-- statement:
--   Support module `RNotes.PartIII.Chapter06.EtaSCocycle` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.EtaSCocycle of the rnote repository at 70aab5fc.

import Definitions.hex_c4.hex_9c.Def_RNotes_PartIII_Chapter06_EtaCuspThird

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartIII.Chapter06.EtaSCocycle
open Complex

noncomputable def mobius (a b c d : ℝ) (z : ℂ) : ℂ :=
  ((a : ℂ) * z + b) / ((c : ℂ) * z + d)

theorem linear_im (c d : ℝ) (z : ℂ) : (((c : ℂ) * z + d) : ℂ).im = c * z.im := by
  simp

theorem linear_ne_zero {c d : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.im) :
    (c : ℂ) * z + d ≠ 0 := by
  intro he
  have hp : 0 < (((c : ℂ) * z + d) : ℂ).im := by
    rw [linear_im]
    exact mul_pos hc hz
  simpa [he] using hp

/-- Determinant-one real Mobius maps preserve the upper half-plane. -/
theorem mobius_im {a b c d : ℝ} (hdet : a * d - b * c = 1) (z : ℂ) :
    (mobius a b c d z).im = z.im / Complex.normSq ((c : ℂ) * z + d) := by
  rw [mobius, Complex.div_im]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.add_re, Complex.mul_re, sub_zero]
  rw [← sub_div]
  congr 1
  calc
    _ = (a * d - b * c) * z.im := by ring
    _ = _ := by rw [hdet, one_mul]

theorem mobius_im_pos {a b c d : ℝ} (hdet : a * d - b * c = 1)
    (hc : 0 < c) {z : ℂ} (hz : 0 < z.im) : 0 < (mobius a b c d z).im := by
  rw [mobius_im hdet]
  exact div_pos hz (Complex.normSq_pos.mpr (linear_ne_zero hc hz))

/-- The principal-root S-cocycle for every determinant-one matrix with positive a,c.
Its exact quarter-turn phase is the one corrected by Dedekind reciprocity. -/
theorem sFactor_cocycle_positive {a b c d : ℝ} (hdet : a * d - b * c = 1)
    (ha : 0 < a) (hc : 0 < c) {z : ℂ} (hz : 0 < z.im) :
    EtaSPhase.sFactor (mobius a b c d z) * EtaSPhase.sFactor ((c : ℂ) * z + d) =
      exp (-(Real.pi : ℂ) * I / 4) * EtaSPhase.sFactor ((a : ℂ) * z + b) := by
  have hγ : 0 < (-I * mobius a b c d z).re := by simpa using mobius_im_pos hdet hc hz
  have hden : 0 < (-I * ((c : ℂ) * z + d)).re := by
    simpa [linear_im] using mul_pos hc hz
  have hnum : 0 < (-I * ((a : ℂ) * z + b)).re := by
    simpa [linear_im] using mul_pos ha hz
  rw [EtaSPhase.sFactor, EtaSPhase.sFactor, ← EtaCuspThird.cpow_mul_right hγ hden]
  have he : (-I * mobius a b c d z) * (-I * ((c : ℂ) * z + d)) =
      -I * (-I * ((a : ℂ) * z + b)) := by
    unfold mobius
    have hd0 : z * (c : ℂ) + d ≠ 0 := by simpa only [mul_comm] using (linear_ne_zero (d := d) hc hz)
    field_simp [linear_ne_zero hc hz, hd0]
  rw [he, EtaCuspThird.halfPower_neg_I hnum]
  rfl

end RNotes.PartIII.Chapter06.EtaSCocycle


