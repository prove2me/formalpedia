-- Prove2me | Definitions.hex_e8.hex_b3.Def_RNotes_PartIII_Chapter06_EtaEuclideanBase
-- name    : RNotes_PartIII_Chapter06_EtaEuclideanBase
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:03:24.049023+00:00
-- url     : https://prove2.me/theorems/e8b3d3c1-ce9d-5e74-b03a-c5c9a58dca13
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.EtaEuclideanBase
-- statement:
--   Support module `RNotes.PartIII.Chapter06.EtaEuclideanBase` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.EtaEuclideanBase of the rnote repository at 70aab5fc.

import Definitions.hex_ba.hex_d5.Def_RNotes_PartIII_Chapter06_EtaTranslations
import Definitions.hex_c1.hex_69.Def_RNotes_PartIII_Chapter06_EtaSCocycle

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartIII.Chapter06.EtaEuclideanBase
open Complex

/-- A normalized integral determinant-one matrix with zero top-left entry
and positive lower-left entry has c=1,b=-1, hence is S*T^d. -/
theorem zero_leading_classification {b d : ℤ} {c : ℕ} (hc : 0 < c)
    (hdet : (0 : ℤ) * d - b * c = 1) : c = 1 ∧ b = -1 := by
  have hcdiv : (c : ℤ) ∣ 1 := ⟨-b, by nlinarith only [hdet]⟩
  have hcdivNat : c ∣ 1 := by exact_mod_cast hcdiv
  have hc1 : c = 1 := Nat.dvd_one.mp hcdivNat
  refine ⟨hc1, ?_⟩
  rw [hc1] at hdet
  norm_num at hdet
  linarith

/-- Integral translations preserve the upper half-plane exactly. -/
theorem translate_im_pos (d : ℤ) {z : ℂ} (hz : 0 < z.im) : 0 < (z + d).im := by
  simpa using hz

/-- The normalized c=1 base word, with the exact integral T multiplier. -/
theorem etaProduct_base_of_S
    (hS : ∀ w : ℂ, 0 < w.im → EtaProductPhase.etaProduct (-1 / w) =
      EtaSPhase.sFactor w * EtaProductPhase.etaProduct w)
    (d : ℤ) {z : ℂ} (hz : 0 < z.im) :
    EtaProductPhase.etaProduct (-1 / (z + d)) =
      EtaSPhase.sFactor (z + d) * EtaTranslations.tPower d * EtaProductPhase.etaProduct z := by
  rw [hS _ (translate_im_pos d hz), EtaTranslations.etaProduct_T_int]
  ring

end RNotes.PartIII.Chapter06.EtaEuclideanBase


