-- Prove2me | Definitions.hex_d7.hex_99.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_OrbitTransport
-- name    : RNotes_PartIII_Chapter02_Entry_2_1_2_OrbitTransport
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:49:16.084643+00:00
-- url     : https://prove2.me/theorems/d7996b8a-a261-54f8-9f5e-d6ce7d5e44d3
-- title:
--   Lost Notebook formalization support module PartIII.Chapter02.Entry_2_1_2_OrbitTransport
-- statement:
--   Support module `RNotes.PartIII.Chapter02.Entry_2_1_2_OrbitTransport` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 2 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter02.Entry_2_1_2_OrbitTransport of the rnote repository at 10f18208.

import Definitions.hex_05.hex_eb.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaNumeratorShift

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! UNCOMPILED / NOT RUN. Algebraic transport along every integral Q-orbit. -/

namespace RNotes.PartIII.Chapter02.Entry_2_1_2.GDup

theorem orbit_predicate_transport212 (Q c : ℂ) (hQ0 : Q ≠ 0) (hc0 : c ≠ 0)
    (P : ℂ → Prop) (hstep : ∀ x : ℂ, x ≠ 0 → (P (Q * x) ↔ P x)) (n : ℤ) :
    P (Q ^ n * c) ↔ P c := by
  have hnat (a : ℂ) (ha : a ≠ 0)
      (hs : ∀ x : ℂ, x ≠ 0 → (P (a * x) ↔ P x)) :
      ∀ k : ℕ, P (a ^ k * c) ↔ P c := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, show a ^ k * a * c = a * (a ^ k * c) by ring]
        exact (hs (a ^ k * c) (mul_ne_zero (pow_ne_zero _ ha) hc0)).trans ih
  cases n with
  | ofNat k => first | exact hnat Q hQ0 hstep k | (have hsimpa_aux := hnat Q hQ0 hstep k; simp only [zpow_natCast] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hnat Q hQ0 hstep k; simp only [zpow_natCast] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta zpow_natCast; simpa only [zpow_natCast] using hnat Q hQ0 hstep k) | simpa only [zpow_natCast] using hnat Q hQ0 hstep k
  | negSucc k =>
      have hinv : ∀ x : ℂ, x ≠ 0 → (P (Q⁻¹ * x) ↔ P x) := by
        intro x hx
        have h := hstep (Q⁻¹ * x) (mul_ne_zero (inv_ne_zero hQ0) hx)
        simpa only [← mul_assoc, mul_inv_cancel₀ hQ0, one_mul] using h.symm
      simpa only [zpow_negSucc, inv_pow] using
        hnat Q⁻¹ (inv_ne_zero hQ0) hinv (k + 1)

theorem thetaAdditionNumerator_zero_orbit212 (Q y z c : ℂ)
    (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (hy0 : y ≠ 0) (hz0 : z ≠ 0) (hc0 : c ≠ 0)
    (hc : thetaAdditionNumerator212 Q y z c = 0) (n : ℤ) :
    thetaAdditionNumerator212 Q y z (Q ^ n * c) = 0 := by
  apply (orbit_predicate_transport212 Q c hQ0 hc0
    (fun x => thetaAdditionNumerator212 Q y z x = 0) ?_ n).mpr hc
  intro x hx
  show thetaAdditionNumerator212 Q y z (Q * x) = 0 ↔ thetaAdditionNumerator212 Q y z x = 0
  rw [thetaAdditionNumerator_shift212 Q y z x hQ hQ0 hx hy0 hz0]
  have hd : x ^ 2 * y * z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx) hy0) hz0
  simp only [div_eq_zero_iff, hd, or_false]

end RNotes.PartIII.Chapter02.Entry_2_1_2.GDup


