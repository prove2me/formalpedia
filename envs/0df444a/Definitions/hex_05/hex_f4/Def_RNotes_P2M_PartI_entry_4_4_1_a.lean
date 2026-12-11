-- Prove2me | Definitions.hex_05.hex_f4.Def_RNotes_P2M_PartI_entry_4_4_1_a
-- name    : RNotes_P2M_PartI_entry_4_4_1_a
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T20:12:17.129157+00:00
-- url     : https://prove2.me/theorems/05f441a1-cbad-5b60-8e8b-62261bdd6398
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_4_4_1_a
-- statement:
--   Support module `RNotes.P2M.PartI.entry_4_4_1_a` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 2 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_4_4_1_a of the rnote repository at 0b235231.

import Definitions.hex_1a.hex_48.Def_RamanujanLostNotebook_PartI_ch04_ch04C
import Definitions.hex_b4.hex_d2.Def_RamanujanLostNotebook_PartI_ch04_ch04LambertTerm
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Mathlib
import Definitions.hex_81.hex_fc.Def_RNotes_PartIII_Chapter04_Entry_4_2_2

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_4_4_1_a`

Title: Cubic reciprocal as a Lambert quotient.
Source: G. E. Andrews and B. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.4.1, p. 117, eq. (4.4.1).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

private theorem e441a_sum (q : ℂ) (hq0 : q ≠ 0) (i : ℕ)
    (ha : ‖q ^ i‖ < 1) (hQ : ‖q ^ 5‖ < 1)
    (hb : ‖q ^ 5 / q ^ i‖ < 1) :
    HasSum (ch04LambertTerm 5 i i q)
      (RNotes.qPochhammerInfinity (q ^ 5) (q ^ 5) ^ 2 *
          RNotes.qPochhammerInfinity (q ^ i * q ^ i) (q ^ 5) *
          RNotes.qPochhammerInfinity (q ^ 5 / (q ^ i * q ^ i)) (q ^ 5) /
        (RNotes.qPochhammerInfinity (q ^ i) (q ^ 5) *
          RNotes.qPochhammerInfinity (q ^ 5 / q ^ i) (q ^ 5)) ^ 2) := by
  let a := q ^ i
  let Q := q ^ 5
  let P := fun x : ℂ => RNotes.qPochhammerInfinity x Q
  have ha0 : a ≠ 0 := pow_ne_zero _ hq0
  have ha1 : a ≠ 1 := by
    intro h
    change ‖a‖ < 1 at ha
    simpa [h] using ha
  have hd : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have haq : ‖a * Q‖ < 1 := by
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) ha hQ.le
  have h := RNotes.PartIII.Chapter04.Entry_4_2_2.kronecker_hasSum
    a Q a ha0 (pow_ne_zero _ hq0) hQ haq hb ha0 ha hb ha1
  have shift : P a = (1 - a) * P (a * Q) := by
    simpa [P, RNotes.finiteQPoch_eq_qPochhammerFactor_prod,
      RNotes.qPochhammerFactor] using
      RNotes.qPochhammerInfinity_eq_finite_mul_shift a Q hQ 1
  have hshift : P (a * Q) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ haq hQ
  have hpa : P a ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ ha hQ
  have hpb : P (Q / a) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hb hQ
  have val :
      (1 - a)⁻¹ * RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue
        a (a * Q) Q a =
      P Q ^ 2 * P (a * a) * P (Q / (a * a)) /
        (P a * P (Q / a)) ^ 2 := by
    unfold RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue
    rw [show a * Q / a = Q by field_simp,
        show a * Q / (a * a) = Q / a by field_simp]
    change (1 - a)⁻¹ *
      (P Q * P Q * P (a * a) * P (Q / (a * a)) /
        (P (a * Q) * P (Q / a) * P a * P (Q / a))) = _
    rw [shift]
    field_simp [hd, hshift, hpb] <;> ring
  have hs := h.mul_left ((1 - a)⁻¹)
  rw [val] at hs
  have he : (fun n : ℤ => (1 - a)⁻¹ *
      ((1 - a) / (1 - a * Q ^ n) * a ^ n)) =
      ch04LambertTerm 5 i i q := by
    funext n
    have hn : a ^ n = q ^ ((i : ℤ) * n) := by
      dsimp [a]
      rw [zpow_mul, zpow_natCast]
    have hm : a * Q ^ n = q ^ (((5 : ℕ) : ℤ) * n + (i : ℤ)) := by
      rw [zpow_add₀ hq0, zpow_mul]
      simp only [zpow_natCast]
      change q ^ i * (q ^ 5) ^ n = (q ^ 5) ^ n * q ^ i
      exact mul_comm _ _
    unfold ch04LambertTerm
    rw [← hn, ← hm]
    simp only [div_eq_mul_inv]
    calc
      _ = ((1 - a)⁻¹ * (1 - a)) * (a ^ n * (1 - a * Q ^ n)⁻¹) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hd, one_mul]
  rw [← he]
  exact hs

theorem entry_4_4_1_a (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ch04C q ≠ 0 ∧ Summable (ch04LambertTerm 5 2 2 q) ∧ Summable (ch04LambertTerm 5 1 1 q) ∧
    (∑' n : ℤ, ch04LambertTerm 5 1 1 q n) ≠ 0 ∧ 1 / ch04C q ^ 3 = (∑' n : ℤ, ch04LambertTerm 5 2 2 q n) / (∑' n : ℤ, ch04LambertTerm 5 1 1 q n) := by
  let P := fun x : ℂ => RNotes.qPochhammerInfinity x (q ^ 5)
  have small (k : ℕ) (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq hk
  have pn (k : ℕ) (hk : k ≠ 0) : P (q ^ k) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (small k hk) (small 5 (by decide))
  have p1 : P q ≠ 0 := by simpa only [pow_one] using pn 1 (by decide)
  have p2 := pn 2 (by decide)
  have p3 := pn 3 (by decide)
  have p4 := pn 4 (by decide)
  have p5 := pn 5 (by decide)
  have d1 : q ^ 5 / q = q ^ 4 := by field_simp <;> ring
  have d2 : q ^ 5 / q ^ 2 = q ^ 3 := by field_simp <;> ring
  have d4 : q ^ 5 / q ^ 4 = q := by field_simp <;> ring
  have s1 := e441a_sum q hq0 1 (small 1 (by decide)) (small 5 (by decide))
    (by rw [pow_one, d1]; exact small 4 (by decide))
  have s2 := e441a_sum q hq0 2 (small 2 (by decide)) (small 5 (by decide))
    (by rw [d2]; exact small 3 (by decide))
  simp only [pow_one, show q * q = q ^ 2 by ring, d1, d2] at s1
  simp only [show q ^ 2 * q ^ 2 = q ^ 4 by ring, d2, d4] at s2
  change HasSum _ (P (q ^ 5) ^ 2 * P (q ^ 2) * P (q ^ 3) /
    (P q * P (q ^ 4)) ^ 2) at s1
  change HasSum _ (P (q ^ 5) ^ 2 * P (q ^ 4) * P q /
    (P (q ^ 2) * P (q ^ 3)) ^ 2) at s2
  have hc : ch04C q = P (q ^ 2) * P (q ^ 3) / (P q * P (q ^ 4)) := rfl
  refine ⟨?_, s2.summable, s1.summable, ?_, ?_⟩
  · rw [hc]
    exact div_ne_zero (mul_ne_zero p2 p3) (mul_ne_zero p1 p4)
  · rw [s1.tsum_eq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ p5) p2) p3)
      (pow_ne_zero _ (mul_ne_zero p1 p4))
  · rw [hc, s1.tsum_eq, s2.tsum_eq]
    field_simp [p1, p2, p3, p4, p5] <;> ring

end RamanujanLostNotebook.PartI


