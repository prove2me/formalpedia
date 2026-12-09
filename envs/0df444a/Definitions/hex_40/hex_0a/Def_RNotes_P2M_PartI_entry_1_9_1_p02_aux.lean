-- Prove2me | Definitions.hex_40.hex_0a.Def_RNotes_P2M_PartI_entry_1_9_1_p02_aux
-- name    : RNotes_P2M_PartI_entry_1_9_1_p02_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-09T10:43:38.749961+00:00
-- url     : https://prove2.me/theorems/400a5aa8-27a9-5801-aa61-4ce3b7c89f47
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_1_9_1_p02_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_1_9_1_p02_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_1_9_1_p02_aux of the rnote repository at 1387cbf0.

import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_fe.hex_a2.Def_RNotes_P2M_PartI_entry_1_7_1_p01
import Definitions.hex_4b.hex_d0.Def_RNotes_P2M_PartI_entry_1_7_1_aux
import Definitions.hex_2d.hex_55.Def_RNotes_PartI_Chapter01_Probe_class_sum
import Definitions.hex_ad.hex_70.Def_RNotes_PartI_Chapter02_Euler251Lattice
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Helper lemmas for Entry 1.9.1 (p02)

The main input is the product form of Entry 1.7.1 (ii),
`φ(q) - φ(q^5) = 2 q f(q^3,q^7) P_4 P_16 / (P_8 P_12)`, proved as the private
`diffId` in `entry_1_7_1_p02.lean`.  Since that declaration is private, the two
private ingredients (`sqDiff` and `diffId`) are restated here verbatim (they are
proved from the public `minus_lanes` dissection and `p71_factorization`), and the
base-`-q` version needed for Entry 1.9.1 (p02) is derived from them.
-/
namespace RamanujanLostNotebook.PartI

open RNotes
open RNotes.PartI.Chapter02.Euler251Lattice

/-- The square-difference identity
`φ(q)^2 - φ(q^5)^2 = 4 q f(q,q^9) f(q^3,q^7)`. -/
private theorem sqDiff (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    thetaPhi q ^ 2 - thetaPhi (q ^ 5) ^ 2 =
      4 * q * ramanujanTheta q (q ^ 9) * ramanujanTheta (q ^ 3) (q ^ 7) := by
  have h := minus_lanes (-q) (neg_ne_zero.2 hq0) (by rwa [norm_neg])
  rw [S_eq_theta (-q) (-1) (neg_ne_zero.2 hq0) (Or.inr rfl) 1 0 1 1
        (by norm_num) (by norm_num),
      S_eq_theta (-q) (-1) (neg_ne_zero.2 hq0) (Or.inr rfl) 5 0 5 5
        (by norm_num) (by norm_num),
      S_eq_theta (-q) (-1) (neg_ne_zero.2 hq0) (Or.inr rfl) 5 4 9 1
        (by norm_num) (by norm_num),
      S_eq_theta (-q) (-1) (neg_ne_zero.2 hq0) (Or.inr rfl) 5 (-2) 3 7
        (by norm_num) (by norm_num)] at h
  have h1 : (-1 : ℂ) * (-q) ^ 1 = q := by ring
  have h3 : (-1 : ℂ) * (-q) ^ 3 = q ^ 3 := by ring
  have h5 : (-1 : ℂ) * (-q) ^ 5 = q ^ 5 := by ring
  have h7 : (-1 : ℂ) * (-q) ^ 7 = q ^ 7 := by ring
  have h9 : (-1 : ℂ) * (-q) ^ 9 = q ^ 9 := by ring
  rw [h1, h3, h5, h7, h9] at h
  simp only [neg_mul_neg, neg_neg] at h
  rw [RNotes.Entry_1_2_2_Probe.ramanujanTheta_swap (q ^ 9) q] at h
  rw [← p71_thetaPhi_eq q, ← p71_thetaPhi_eq (q ^ 5),
    ← p71_ramanujanTheta_eq q (q ^ 9), ← p71_ramanujanTheta_eq (q ^ 3) (q ^ 7)] at h
  convert h using 1 <;> ring

/-- `f(q,q^9) ≠ 0` for `q ≠ 0` and `‖q‖ < 1`. -/
private theorem f_one_nine_ne (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ramanujanTheta q (q ^ 9) ≠ 0 := by
  have h := p71_jtpPos q hq0 hq 1 9 (by norm_num)
  simp only [pow_one, Nat.reduceAdd] at h
  rw [p71_ramanujanTheta_eq, h]
  apply mul_ne_zero
  · apply mul_ne_zero
    · exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
        (by rwa [norm_neg]) (p71_normPow q hq 10 (by norm_num))
    · exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
        (by rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num))
        (p71_normPow q hq 10 (by norm_num))
  · exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (p71_normPow q hq 10 (by norm_num)) (p71_normPow q hq 10 (by norm_num))

/-- The product form of Entry 1.7.1 (ii):
`φ(q) - φ(q^5) = 2 q f(q^3,q^7) P_4 P_16 / (P_8 P_12)`. -/
private theorem diffId (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    thetaPhi q - thetaPhi (q ^ 5) =
      2 * q * ramanujanTheta (q ^ 3) (q ^ 7) *
        qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20) /
          (qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20)) := by
  have hsq := sqDiff q hq0 hq
  have hf := p71_factorization q hq0 hq
  have hFne : ramanujanTheta q (q ^ 9) ≠ 0 := f_one_nine_ne q hq0 hq
  have hP4 : qPochInf (q ^ 4) (q ^ 20) ≠ 0 := by
    change RNotes.qPochhammerInfinity (q ^ 4) (q ^ 20) ≠ 0
    exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (p71_normPow q hq 4 (by norm_num)) (p71_normPow q hq 20 (by norm_num))
  have hP16 : qPochInf (q ^ 16) (q ^ 20) ≠ 0 := by
    change RNotes.qPochhammerInfinity (q ^ 16) (q ^ 20) ≠ 0
    exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (p71_normPow q hq 16 (by norm_num)) (p71_normPow q hq 20 (by norm_num))
  have hP8 : qPochInf (q ^ 8) (q ^ 20) ≠ 0 := by
    change RNotes.qPochhammerInfinity (q ^ 8) (q ^ 20) ≠ 0
    exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (p71_normPow q hq 8 (by norm_num)) (p71_normPow q hq 20 (by norm_num))
  have hP12 : qPochInf (q ^ 12) (q ^ 20) ≠ 0 := by
    change RNotes.qPochhammerInfinity (q ^ 12) (q ^ 20) ≠ 0
    exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (p71_normPow q hq 12 (by norm_num)) (p71_normPow q hq 20 (by norm_num))
  have hsum : thetaPhi q + thetaPhi (q ^ 5) ≠ 0 := by
    rw [hf]
    apply div_ne_zero
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hFne) hP8) hP12
    · exact mul_ne_zero hP4 hP16
  have hmain : (thetaPhi q - thetaPhi (q ^ 5)) *
      (qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20)) =
      2 * q * ramanujanTheta (q ^ 3) (q ^ 7) * qPochInf (q ^ 4) (q ^ 20) *
        qPochInf (q ^ 16) (q ^ 20) := by
    apply mul_left_cancel₀ hsum
    calc
      (thetaPhi q + thetaPhi (q ^ 5)) *
          ((thetaPhi q - thetaPhi (q ^ 5)) *
            (qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20)))
          = (thetaPhi q ^ 2 - thetaPhi (q ^ 5) ^ 2) *
              (qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20)) := by ring
      _ = (4 * q * ramanujanTheta q (q ^ 9) * ramanujanTheta (q ^ 3) (q ^ 7)) *
              (qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20)) := by rw [hsq]
      _ = (thetaPhi q + thetaPhi (q ^ 5)) *
            (2 * q * ramanujanTheta (q ^ 3) (q ^ 7) * qPochInf (q ^ 4) (q ^ 20) *
              qPochInf (q ^ 16) (q ^ 20)) := by
            rw [hf]
            field_simp [hFne, hP4, hP16]
            ring
  rw [eq_div_iff (mul_ne_zero hP8 hP12)]
  exact hmain

/-- The base-`-q` form of Entry 1.7.1 (ii):
`φ(-q) - φ(-q^5) = -2 q f(-q^3,-q^7) P_4 P_16 / (P_8 P_12)`, where all
products are base `q^20`. -/
theorem p92_diffId_neg (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    thetaPhi (-q) - thetaPhi (-(q ^ 5)) =
      -2 * q * ramanujanTheta (-(q ^ 3)) (-(q ^ 7)) *
        qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20) /
          (qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20)) := by
  have h := diffId (-q) (neg_ne_zero.mpr hq0) (by rwa [norm_neg])
  rw [show (-q) ^ 5 = -(q ^ 5) by ring,
      show (-q) ^ 3 = -(q ^ 3) by ring,
      show (-q) ^ 7 = -(q ^ 7) by ring,
      show (-q) ^ 4 = q ^ 4 by ring,
      show (-q) ^ 16 = q ^ 16 by ring,
      show (-q) ^ 8 = q ^ 8 by ring,
      show (-q) ^ 12 = q ^ 12 by ring,
      show (-q) ^ 20 = q ^ 20 by ring] at h
  rw [show (2 : ℂ) * (-q) = -2 * q by ring] at h
  exact h

end RamanujanLostNotebook.PartI


