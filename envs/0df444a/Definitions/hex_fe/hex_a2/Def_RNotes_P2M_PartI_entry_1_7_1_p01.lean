-- Prove2me | Definitions.hex_fe.hex_a2.Def_RNotes_P2M_PartI_entry_1_7_1_p01
-- name    : RNotes_P2M_PartI_entry_1_7_1_p01
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-09T06:24:27.539508+00:00
-- url     : https://prove2.me/theorems/fea2fedb-eb72-5dff-ac5e-3017c710db86
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_1_7_1_p01
-- statement:
--   Support module `RNotes.P2M.PartI.entry_1_7_1_p01` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 2 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_1_7_1_p01 of the rnote repository at ea7f0168.

import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_13.hex_41.Def_RNotes_P2M_PartI_entry_1_5_1_p01
import Definitions.hex_dc.hex_64.Def_RNotes_P2M_PartI_entry_1_6_1_p03
import Definitions.hex_4b.hex_d0.Def_RNotes_P2M_PartI_entry_1_7_1_aux
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_7_1_p01`

Title: Theta refinement 1.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.7.1, p. 28, eq. (i).
Follows from: the Schroeter parity identity `f(-q,-q^4)f(-q^2,-q^3) + f(q,q^4)f(q^2,q^3)
= 2 f(q^3,q^7) f(q^4,q^6)` (proved in `entry_1_7_1_aux`), the Jacobi triple product, the
modulus-20 residue splitting of `qPochhammerInfinity`, `entry163_phi`, and the product form
(1.1.2) of `ch1R`.
-/
namespace RamanujanLostNotebook.PartI

open RNotes

/-- The negative-`q` cleared identity
`φ(-q) + φ(-q^5) = 2 f(q^3,q^7) f(q^4,q^6) (q^4;q^20)_∞ (q^16;q^20)_∞ /
  (f(-q^4,-q^16) f(-q^8,-q^12))`, cross-multiplied. -/
theorem p71_negId (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (thetaPhi (-q) + thetaPhi (-(q ^ 5))) *
        (qPochhammerInfinity (q ^ 4) (q ^ 20) * qPochhammerInfinity (q ^ 16) (q ^ 20)) =
      2 * RNotes.ramanujanTheta (-q) (-(q ^ 9)) *
        (qPochhammerInfinity (q ^ 8) (q ^ 20) * qPochhammerInfinity (q ^ 12) (q ^ 20)) := by
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℂ, ∀ j, qPochhammerInfinity (q ^ j) (q ^ 20) = X j :=
    ⟨_, fun _ => rfl⟩
  have hXne : ∀ j, 0 < j → X j ≠ 0 := fun j hj => by
    rw [← hX]; exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (p71_normPow q hq j hj) (p71_normPow q hq 20 (by norm_num))
  have hb5 : ∀ j, qPochhammerInfinity (q ^ j) (q ^ 5) =
      X j * X (j + 5) * X (j + 10) * X (j + 15) := fun j => by
    rw [p71_splitPow q hq j 5 4 (by norm_num) (by norm_num)]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_zero, add_zero,
      mul_one, Nat.reduceMul, hX]
  have hb10 : ∀ j, qPochhammerInfinity (q ^ j) (q ^ 10) = X j * X (j + 10) := fun j => by
    rw [p71_splitPow q hq j 10 2 (by norm_num) (by norm_num)]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_zero, add_zero,
      mul_one, Nat.reduceMul, hX]
  have hM : ∀ j, 0 < j → qPochhammerInfinity (-(q ^ j)) (q ^ 10) =
      X (2 * j) / (X j * X (j + 10)) := fun j hj => by
    rw [eq_div_iff (mul_ne_zero (hXne j hj) (hXne _ (by omega))), ← hX, ← hX, ← hX]
    exact p71_negAtom q hq j
  have hS := p71_schroeter (-(q ^ 1)) (-(q ^ 4)) (-(q ^ 2)) (-(q ^ 3))
    (neg_ne_zero.2 (pow_ne_zero _ hq0)) (neg_ne_zero.2 (pow_ne_zero _ hq0))
    (neg_ne_zero.2 (pow_ne_zero _ hq0)) (neg_ne_zero.2 (pow_ne_zero _ hq0)) (by ring)
    (by rw [neg_mul_neg, ← pow_add]; exact p71_normPow q hq _ (by norm_num))
  simp only [neg_neg, neg_mul_neg, ← pow_add, Nat.reduceAdd] at hS
  rw [p71_jtpNeg q hq0 hq 1 4 (by norm_num), p71_jtpNeg q hq0 hq 2 3 (by norm_num),
    p71_jtpPos q hq0 hq 1 4 (by norm_num), p71_jtpPos q hq0 hq 2 3 (by norm_num),
    p71_jtpPos q hq0 hq 3 7 (by norm_num), p71_jtpPos q hq0 hq 4 6 (by norm_num)] at hS
  simp only [Nat.reduceAdd, hb5, hb10, p71_negSplit q hq] at hS
  rw [hM 1 (by norm_num), hM 2 (by norm_num), hM 3 (by norm_num), hM 4 (by norm_num),
    hM 6 (by norm_num), hM 7 (by norm_num), hM 8 (by norm_num), hM 9 (by norm_num)] at hS
  have e1 := p71_splitPow q hq 1 1 20 (by norm_num) (by norm_num)
  have e2 := p71_splitPow q hq 2 2 10 (by norm_num) (by norm_num)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul,
    Nat.reduceAdd, hX] at e1 e2
  rw [pow_one] at e1
  have hF := p71_jtpNeg q hq0 hq 1 9 (by norm_num)
  simp only [Nat.reduceAdd, hb10] at hF
  rw [pow_one] at hF
  rw [entry163_phi q hq hq0,
    entry163_phi (q ^ 5) (p71_normPow q hq 5 (by norm_num)) (pow_ne_zero _ hq0)]
  simp only [entry163E]
  rw [show (q ^ 5) ^ 2 = q ^ 10 by ring, e1, e2, hF]
  simp only [hb5, hb10, hX, Nat.reduceAdd, Nat.reduceMul] at hS ⊢
  linear_combination (norm := skip) (X 4 * X 16 *
    (X 1 * X 3 * X 7 * X 9 * X 11 * X 13 * X 17 * X 19) / (X 10 * X 20)) * hS
  field_simp [hXne 1 (by norm_num), hXne 2 (by norm_num), hXne 3 (by norm_num),
    hXne 4 (by norm_num), hXne 5 (by norm_num), hXne 6 (by norm_num), hXne 7 (by norm_num),
    hXne 8 (by norm_num), hXne 9 (by norm_num), hXne 10 (by norm_num), hXne 11 (by norm_num),
    hXne 12 (by norm_num), hXne 13 (by norm_num), hXne 14 (by norm_num),
    hXne 15 (by norm_num), hXne 16 (by norm_num), hXne 17 (by norm_num),
    hXne 18 (by norm_num), hXne 19 (by norm_num), hXne 20 (by norm_num)]
  ring

/-- The factorization of (1.6.6) (Entry 1.7.1 (i)), in clean product form:
`φ(q) + φ(q^5) = 2 f(q,q^9) (q^8;q^20)_∞ (q^12;q^20)_∞ / ((q^4;q^20)_∞ (q^16;q^20)_∞)`. -/
theorem p71_factorization (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    thetaPhi q + thetaPhi (q ^ 5) =
      2 * ramanujanTheta q (q ^ 9) *
        qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20) /
          (qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20)) := by
  have h := p71_negId (-q) (neg_ne_zero.2 hq0) (by rwa [norm_neg])
  rw [neg_neg, show -((-q) ^ 5) = q ^ 5 by ring, show -((-q) ^ 9) = q ^ 9 by ring,
    show (-q) ^ 4 = q ^ 4 by ring, show (-q) ^ 8 = q ^ 8 by ring,
    show (-q) ^ 12 = q ^ 12 by ring, show (-q) ^ 16 = q ^ 16 by ring,
    show (-q) ^ 20 = q ^ 20 by ring] at h
  simp only [p71_qPochInf_eq, p71_ramanujanTheta_eq]
  rw [eq_div_iff (mul_ne_zero
    (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (p71_normPow q hq 4 (by norm_num))
      (p71_normPow q hq 20 (by norm_num)))
    (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (p71_normPow q hq 16 (by norm_num))
      (p71_normPow q hq 20 (by norm_num))))]
  linear_combination h

end RamanujanLostNotebook.PartI


