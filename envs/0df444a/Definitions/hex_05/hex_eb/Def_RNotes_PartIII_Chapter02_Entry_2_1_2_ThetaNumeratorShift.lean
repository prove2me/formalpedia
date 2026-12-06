-- Prove2me | Definitions.hex_05.hex_eb.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaNumeratorShift
-- name    : RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaNumeratorShift
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:47:07.828001+00:00
-- url     : https://prove2.me/theorems/05eb8949-a79b-537a-9a55-be7ded239aa1
-- title:
--   Lost Notebook formalization support module PartIII.Chapter02.Entry_2_1_2_ThetaNumeratorShift
-- statement:
--   Support module `RNotes.PartIII.Chapter02.Entry_2_1_2_ThetaNumeratorShift` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter02.Entry_2_1_2_ThetaNumeratorShift of the rnote repository at 10f18208.

import Definitions.hex_7a.hex_07.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaPoleExtension

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! UNCOMPILED / NOT RUN. Global numerator/denominator scaling identities on
the punctured plane, including their zeros. These identities transport the
base-pole cancellations without assuming the addition theorem. -/

namespace RNotes.PartIII.Chapter02.Entry_2_1_2.GDup

open Filter
open scoped Topology

theorem thetaPair_deriv_shift212 (Q x : ℂ) (hQ : ‖Q‖ < 1)
    (hQ0 : Q ≠ 0) (hx0 : x ≠ 0) :
    deriv (thetaPair212 Q) (Q * x) =
      (thetaPair212 Q x - x * deriv (thetaPair212 Q) x) / (Q * x ^ 2) := by
  have hl := (thetaPair_differentiableAt212 Q (Q * x) hQ
    (mul_ne_zero hQ0 hx0)).hasDerivAt.comp x ((hasDerivAt_id x).const_mul Q)
  have hr := (thetaPair_differentiableAt212 Q x hQ hx0).hasDerivAt.neg.div
    (hasDerivAt_id x) hx0
  have he : (fun w : ℂ => thetaPair212 Q (Q * w)) =ᶠ[𝓝 x]
      (fun w : ℂ => -thetaPair212 Q w / w) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx0] with w hw
    exact thetaPair_shift212 Q w hQ hQ0 hw
  have hh := hl.deriv.symm.trans (he.deriv_eq.trans hr.deriv)
  simp only [one_mul, mul_one, id, Pi.neg_apply] at hh
  field_simp [hQ0, hx0] at hh ⊢
  linear_combination hh

theorem thetaAdditionDenominator_shift212 (Q y z x : ℂ)
    (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hz0 : z ≠ 0) :
    thetaAdditionDenominator212 Q y z (Q * x) =
      thetaAdditionDenominator212 Q y z x / (x ^ 2 * y * z) := by
  unfold thetaAdditionDenominator212
  rw [show Q * x * y * z = Q * (x * y * z) by ring,
    thetaPair_shift212 Q x hQ hQ0 hx0,
    thetaPair_shift212 Q (x * y * z) hQ hQ0 (mul_ne_zero (mul_ne_zero hx0 hy0) hz0)]
  field_simp [hx0, hy0, hz0]
  try ring

theorem thetaAdditionNumerator_shift212 (Q y z x : ℂ)
    (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hz0 : z ≠ 0) :
    thetaAdditionNumerator212 Q y z (Q * x) =
      thetaAdditionNumerator212 Q y z x / (x ^ 2 * y * z) := by
  unfold thetaAdditionNumerator212
  rw [show Q * x * y * z = Q * (x * y * z) by ring,
    show Q * x * y = Q * (x * y) by ring,
    show Q * x * z = Q * (x * z) by ring,
    thetaPair_shift212 Q x hQ hQ0 hx0,
    thetaPair_shift212 Q (x * y * z) hQ hQ0 (mul_ne_zero (mul_ne_zero hx0 hy0) hz0),
    thetaPair_shift212 Q (x * y) hQ hQ0 (mul_ne_zero hx0 hy0),
    thetaPair_shift212 Q (x * z) hQ hQ0 (mul_ne_zero hx0 hz0),
    thetaPair_deriv_shift212 Q x hQ hQ0 hx0,
    thetaPair_deriv_shift212 Q (x * y * z) hQ hQ0 (mul_ne_zero (mul_ne_zero hx0 hy0) hz0)]
  field_simp [hQ0, hx0, hy0, hz0]
  ring

end RNotes.PartIII.Chapter02.Entry_2_1_2.GDup


