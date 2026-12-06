-- Prove2me | Definitions.hex_71.hex_c0.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaAdditionShift
-- name    : RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaAdditionShift
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:46:08.004824+00:00
-- url     : https://prove2.me/theorems/71c077a7-e473-51cf-88d8-423751eb6f65
-- title:
--   Lost Notebook formalization support module PartIII.Chapter02.Entry_2_1_2_ThetaAdditionShift
-- statement:
--   Support module `RNotes.PartIII.Chapter02.Entry_2_1_2_ThetaAdditionShift` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter02.Entry_2_1_2_ThetaAdditionShift of the rnote repository at 10f18208.

import Definitions.hex_79.hex_b9.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaPoleNumerator

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! UNCOMPILED / NOT RUN. The actual addition defect is Q-periodic on its
regular locus. Values at its two pole orbits still require extension. -/

namespace RNotes.PartIII.Chapter02.Entry_2_1_2.GDup

open RNotes.PartIII.Basic.QSeries

noncomputable def thetaAdditionDefect212 (Q y z x : ℂ) : ℂ :=
  1 + thetaLog212 Q x + thetaLog212 Q y + thetaLog212 Q z -
    thetaLog212 Q (x * y * z) -
    qPochhammerInf Q Q ^ 2 * thetaPair212 Q (x * y) * thetaPair212 Q (x * z) *
      thetaPair212 Q (y * z) /
      (thetaPair212 Q x * thetaPair212 Q y * thetaPair212 Q z *
        thetaPair212 Q (x * y * z))

theorem thetaAdditionDefect_eq_quotient212 (Q y z x : ℂ)
    (hx : thetaPair212 Q x ≠ 0) (hy : thetaPair212 Q y ≠ 0)
    (hz : thetaPair212 Q z ≠ 0) (hxyz : thetaPair212 Q (x * y * z) ≠ 0) :
    thetaAdditionDefect212 Q y z x = thetaAdditionNumerator212 Q y z x /
      (thetaPair212 Q x * thetaPair212 Q (x * y * z) *
        thetaPair212 Q y * thetaPair212 Q z) := by
  unfold thetaAdditionDefect212 thetaAdditionNumerator212 thetaLog212
  simp only [logDeriv_apply]
  field_simp [hx, hy, hz, hxyz]
  ring

theorem thetaAdditionDefect_shift212 (Q y z x : ℂ)
    (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hz0 : z ≠ 0)
    (hx : ∀ m : ℤ, x ≠ Q ^ m) (hy : ∀ m : ℤ, y ≠ Q ^ m)
    (hz : ∀ m : ℤ, z ≠ Q ^ m) (hxyz : ∀ m : ℤ, x * y * z ≠ Q ^ m) :
    thetaAdditionDefect212 Q y z (Q * x) = thetaAdditionDefect212 Q y z x := by
  have hB1 := thetaPair_ne_zero212 Q x hQ hQ0 hx0 hx
  have hB2 := thetaPair_ne_zero212 Q y hQ hQ0 hy0 hy
  have hB3 := thetaPair_ne_zero212 Q z hQ hQ0 hz0 hz
  have hB4 := thetaPair_ne_zero212 Q (x * y * z) hQ hQ0
    (mul_ne_zero (mul_ne_zero hx0 hy0) hz0) hxyz
  unfold thetaAdditionDefect212
  rw [show Q * x * y * z = Q * (x * y * z) by ring,
    show Q * x * y = Q * (x * y) by ring,
    show Q * x * z = Q * (x * z) by ring,
    thetaLog_shift212 Q x hQ hQ0 hx0 hx,
    thetaLog_shift212 Q (x * y * z) hQ hQ0
      (mul_ne_zero (mul_ne_zero hx0 hy0) hz0) hxyz,
    thetaPair_shift212 Q (x * y) hQ hQ0 (mul_ne_zero hx0 hy0),
    thetaPair_shift212 Q (x * z) hQ hQ0 (mul_ne_zero hx0 hz0),
    thetaPair_shift212 Q x hQ hQ0 hx0,
    thetaPair_shift212 Q (x * y * z) hQ hQ0 (mul_ne_zero (mul_ne_zero hx0 hy0) hz0)]
  field_simp [hx0, hy0, hz0, hB1, hB2, hB3, hB4]
  ring

end RNotes.PartIII.Chapter02.Entry_2_1_2.GDup


