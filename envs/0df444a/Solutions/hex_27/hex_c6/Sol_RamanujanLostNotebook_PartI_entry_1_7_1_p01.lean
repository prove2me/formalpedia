-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_1_7_1_p01
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-09T01:37:50.53882+00:00
-- url     : https://prove2.me/submissions/d9242dfc-e950-405a-aca7-a0d5e37543b3

import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Theorems.hex_25.hex_c9.Thm_RamanujanLostNotebook_PartI_entry_1_5_1_p01
import Definitions.hex_4c.hex_df.Def_RNotes_PartI_Chapter03_Entry_3_2_10
import Definitions.hex_9a.hex_7e.Def_RNotes_PartI_Chapter02_ProductDerivative
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_ad.hex_70.Def_RNotes_PartI_Chapter02_Euler251Lattice
import Definitions.hex_89.hex_9b.Def_RNotes_PartI_Chapter12_PFNotation
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Definitions.hex_b8.hex_9e.Def_RNotes_PartII_Chapter06_Entry_6_3_7_SearsAugmentation
import Definitions.hex_71.hex_b3.Def_RNotes_Foundation_JacobiWeightedCubeDissection
import Definitions.hex_4c.hex_df.Def_RNotes_PartI_Chapter03_Entry_3_2_10
import Definitions.hex_9a.hex_7e.Def_RNotes_PartI_Chapter02_ProductDerivative
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_ad.hex_70.Def_RNotes_PartI_Chapter02_Euler251Lattice
import Definitions.hex_89.hex_9b.Def_RNotes_PartI_Chapter12_PFNotation
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Definitions.hex_b8.hex_9e.Def_RNotes_PartII_Chapter06_Entry_6_3_7_SearsAugmentation
import Definitions.hex_71.hex_b3.Def_RNotes_Foundation_JacobiWeightedCubeDissection
import Definitions.hex_4b.hex_d0.Def_RNotes_P2M_PartI_entry_1_7_1_aux
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Mathlib
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF

section

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_6_1_p03`

Title: Degree-five quotient 3.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.6.1, p. 26, eq. (iii).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes
open RNotes.PartI.Chapter02.Euler251Lattice
open scoped BigOperators

noncomputable def entry163E (q : ℂ) : ℂ :=
  qPochhammerInfinity q q

private noncomputable def entry163J (a b : ℂ) : ℂ :=
  ramanujanThetaProduct a b

theorem entry163_pow_norm_lt (q : ℂ) (hq : ‖q‖ < 1)
    (n : ℕ) (hn : n ≠ 0) : ‖q ^ n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hn

private def entry163ModFiveEquiv : (Fin 5 × ℕ) ≃ ℕ where
  toFun p := p.1.val + 5 * p.2
  invFun n := (⟨n % 5, Nat.mod_lt _ (by decide)⟩, n / 5)
  left_inv := by
    rintro ⟨i, n⟩
    have hi := i.isLt
    apply Prod.ext
    · apply Fin.ext
      change (i.val + 5 * n) % 5 = i.val
      omega
    · change (i.val + 5 * n) / 5 = n
      omega
  right_inv := by
    intro n
    change n % 5 + 5 * (n / 5) = n
    omega

private theorem entry163_qp_split5 (a Q : ℂ) (hQ : ‖Q‖ < 1) :
    qPochhammerInfinity a Q =
      ∏ i : Fin 5, qPochhammerInfinity (a * Q ^ i.val) (Q ^ 5) := by
  let f := qPochhammerFactor a Q
  have hm : Multipliable (fun x : Fin 5 × ℕ => f (entry163ModFiveEquiv x)) :=
    (entry163ModFiveEquiv.multipliable_iff (f := f)).mpr
      (qPochhammer_converges a Q hQ).multipliable
  have hrow (i : Fin 5) :
      (fun n : ℕ => f (entry163ModFiveEquiv (i, n))) =
        qPochhammerFactor (a * Q ^ i.val) (Q ^ 5) := by
    funext n
    simp only [f, entry163ModFiveEquiv, Equiv.coe_fn_mk,
      qPochhammerFactor, pow_add, pow_mul]
    ring
  have hQ5 : ‖Q ^ 5‖ < 1 :=
    entry163_pow_norm_lt Q hQ 5 (by norm_num)
  have hrows (i : Fin 5) :
      Multipliable (fun n : ℕ => f (entry163ModFiveEquiv (i, n))) := by
    rw [hrow]
    exact (qPochhammer_converges _ _ hQ5).multipliable
  calc
    qPochhammerInfinity a Q =
        ∏' x : Fin 5 × ℕ, f (entry163ModFiveEquiv x) :=
      (entry163ModFiveEquiv.tprod_eq f).symm
    _ = ∏' i : Fin 5, ∏' n : ℕ, f (entry163ModFiveEquiv (i, n)) :=
      hm.tprod_prod' hrows
    _ = ∏' i : Fin 5, qPochhammerInfinity (a * Q ^ i.val) (Q ^ 5) := by
      apply tprod_congr
      intro i
      rw [hrow]
      rfl
    _ = _ := by rw [tprod_fintype]

private theorem entry163_J_eq_theta (a b : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : ‖a * b‖ < 1) :
    entry163J a b = RNotes.ramanujanTheta a b := by
  change ramanujanThetaProduct a b = RNotes.ramanujanTheta a b
  exact (ramanujanTheta_eq_thetaProduct a b ha hb hab).symm

private theorem entry163_J_minus_self (q : ℂ) (hq : ‖q‖ < 1) :
    entry163J (-q) (-q) = entry163E q ^ 2 / entry163E (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 :=
    entry163_pow_norm_lt q hq 2 (by norm_num)
  have hsplit := qPochhammerInfinity_even_odd q q hq
  rw [show q * q = q ^ 2 by ring] at hsplit
  change entry163E q =
    qPochhammerInfinity q (q ^ 2) * entry163E (q ^ 2) at hsplit
  have hE2 : entry163E (q ^ 2) ≠ 0 := by
    change qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0
    exact eulerPochhammerInfinity_ne_zero (q ^ 2) hq2
  unfold entry163J ramanujanThetaProduct
  rw [show (-q) * (-q) = q ^ 2 by ring]
  simp only [neg_neg]
  rw [hsplit]
  field_simp [hE2] <;> simp only [entry163E] <;> ring

private theorem entry163_J_half_self (q : ℂ) (hq : ‖q‖ < 1) :
    entry163J (q ^ 2) 1 =
      2 * entry163E (q ^ 4) ^ 2 / entry163E (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 :=
    entry163_pow_norm_lt q hq 2 (by norm_num)
  have hmul := qPochhammerInfinity_mul_neg (q ^ 2) (q ^ 2) hq2
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hmul
  change entry163E (q ^ 2) *
    qPochhammerInfinity (-(q ^ 2)) (q ^ 2) = entry163E (q ^ 4) at hmul
  have hmul' :
      qPochhammerInfinity (-(q ^ 2)) (q ^ 2) * entry163E (q ^ 2) =
        entry163E (q ^ 4) := by
    simpa [mul_comm] using hmul
  have hshift :=
    RNotes.PartII.Chapter06.Entry_6_3_7_SearsAugmentation.qPochhammerInfinity_shift
      (-1) (q ^ 2) hq2
  have hshift' :
      qPochhammerInfinity (-1) (q ^ 2) =
        2 * qPochhammerInfinity (-(q ^ 2)) (q ^ 2) := by
    norm_num [neg_one_mul] at hshift
    exact hshift
  have hE2 : entry163E (q ^ 2) ≠ 0 := by
    change qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0
    exact eulerPochhammerInfinity_ne_zero (q ^ 2) hq2
  unfold entry163J ramanujanThetaProduct
  simp only [mul_one]
  rw [hshift', ← hmul']
  field_simp [hE2] <;> simp only [entry163E] <;> ring

private theorem entry163_raw_minus (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    entry163J (-q) (-q) ^ 2 -
        entry163J (-(q ^ 5)) (-(q ^ 5)) ^ 2 =
      -4 * q *
        (entry163J (-(q ^ 9)) (-q) *
          entry163J (-(q ^ 3)) (-(q ^ 7))) := by
  have hq2 : ‖q ^ 2‖ < 1 :=
    entry163_pow_norm_lt q hq 2 (by norm_num)
  have hq10 : ‖q ^ 10‖ < 1 :=
    entry163_pow_norm_lt q hq 10 (by norm_num)
  have h := minus_lanes q hq0 hq
  rw [
    S_eq_theta q (-1) hq0 (Or.inr rfl) 1 0 1 1
      (by norm_num) (by norm_num),
    S_eq_theta q (-1) hq0 (Or.inr rfl) 5 0 5 5
      (by norm_num) (by norm_num),
    S_eq_theta q (-1) hq0 (Or.inr rfl) 5 4 9 1
      (by norm_num) (by norm_num),
    S_eq_theta q (-1) hq0 (Or.inr rfl) 5 (-2) 3 7
      (by norm_num) (by norm_num)] at h
  simp only [neg_one_mul, pow_one] at h
  have hJ1 : entry163J (-q) (-q) = RNotes.ramanujanTheta (-q) (-q) :=
    entry163_J_eq_theta (-q) (-q)
      (neg_ne_zero.mpr hq0) (neg_ne_zero.mpr hq0)
      (by simpa [show (-q) * (-q) = q ^ 2 by ring] using hq2)
  have hJ5 :
      entry163J (-(q ^ 5)) (-(q ^ 5)) =
        RNotes.ramanujanTheta (-(q ^ 5)) (-(q ^ 5)) :=
    entry163_J_eq_theta (-(q ^ 5)) (-(q ^ 5))
      (neg_ne_zero.mpr (pow_ne_zero 5 hq0))
      (neg_ne_zero.mpr (pow_ne_zero 5 hq0))
      (by
        simpa [show (-(q ^ 5)) * (-(q ^ 5)) = q ^ 10 by ring] using hq10)
  have hJ91 :
      entry163J (-(q ^ 9)) (-q) = RNotes.ramanujanTheta (-(q ^ 9)) (-q) :=
    entry163_J_eq_theta (-(q ^ 9)) (-q)
      (neg_ne_zero.mpr (pow_ne_zero 9 hq0)) (neg_ne_zero.mpr hq0)
      (by simpa [show (-(q ^ 9)) * (-q) = q ^ 10 by ring] using hq10)
  have hJ37 :
      entry163J (-(q ^ 3)) (-(q ^ 7)) =
        RNotes.ramanujanTheta (-(q ^ 3)) (-(q ^ 7)) :=
    entry163_J_eq_theta (-(q ^ 3)) (-(q ^ 7))
      (neg_ne_zero.mpr (pow_ne_zero 3 hq0))
      (neg_ne_zero.mpr (pow_ne_zero 7 hq0))
      (by
        simpa [show (-(q ^ 3)) * (-(q ^ 7)) = q ^ 10 by ring] using hq10)
  rw [← hJ1, ← hJ5, ← hJ91, ← hJ37] at h
  exact h

private theorem entry163_raw_half (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    entry163J (q ^ 2) 1 ^ 2 -
        q ^ 2 * entry163J (q ^ 10) 1 ^ 2 =
      4 * (entry163J (q ^ 4) (q ^ 6) *
        entry163J (q ^ 8) (q ^ 2)) := by
  have hq2 : ‖q ^ 2‖ < 1 :=
    entry163_pow_norm_lt q hq 2 (by norm_num)
  have hq10 : ‖q ^ 10‖ < 1 :=
    entry163_pow_norm_lt q hq 10 (by norm_num)
  have h := half_lanes q hq0 hq
  rw [
    S_eq_theta q 1 hq0 (Or.inl rfl) 1 1 2 0
      (by norm_num) (by norm_num),
    S_eq_theta q 1 hq0 (Or.inl rfl) 5 5 10 0
      (by norm_num) (by norm_num),
    S_eq_theta q 1 hq0 (Or.inl rfl) 5 (-1) 4 6
      (by norm_num) (by norm_num),
    S_eq_theta q 1 hq0 (Or.inl rfl) 5 3 8 2
      (by norm_num) (by norm_num)] at h
  simp only [one_mul, pow_zero] at h
  have hJ2 : entry163J (q ^ 2) 1 = RNotes.ramanujanTheta (q ^ 2) 1 :=
    entry163_J_eq_theta (q ^ 2) 1 (pow_ne_zero 2 hq0) one_ne_zero
      (by simpa using hq2)
  have hJ10 : entry163J (q ^ 10) 1 = RNotes.ramanujanTheta (q ^ 10) 1 :=
    entry163_J_eq_theta (q ^ 10) 1 (pow_ne_zero 10 hq0) one_ne_zero
      (by simpa using hq10)
  have hJ46 :
      entry163J (q ^ 4) (q ^ 6) = RNotes.ramanujanTheta (q ^ 4) (q ^ 6) :=
    entry163_J_eq_theta (q ^ 4) (q ^ 6)
      (pow_ne_zero 4 hq0) (pow_ne_zero 6 hq0)
      (by simpa [show q ^ 4 * q ^ 6 = q ^ 10 by ring] using hq10)
  have hJ82 :
      entry163J (q ^ 8) (q ^ 2) = RNotes.ramanujanTheta (q ^ 8) (q ^ 2) :=
    entry163_J_eq_theta (q ^ 8) (q ^ 2)
      (pow_ne_zero 8 hq0) (pow_ne_zero 2 hq0)
      (by simpa [show q ^ 8 * q ^ 2 = q ^ 10 by ring] using hq10)
  rw [← hJ2, ← hJ10, ← hJ46, ← hJ82] at h
  exact h

private theorem entry163_odd_product (q : ℂ) (hq : ‖q‖ < 1) :
    entry163J (-(q ^ 9)) (-q) * entry163J (-(q ^ 3)) (-(q ^ 7)) *
        entry163E (q ^ 2) * entry163E (q ^ 5) =
      entry163E q * entry163E (q ^ 10) ^ 3 := by
  have hq2 : ‖q ^ 2‖ < 1 :=
    entry163_pow_norm_lt q hq 2 (by norm_num)
  have hq5 : ‖q ^ 5‖ < 1 :=
    entry163_pow_norm_lt q hq 5 (by norm_num)
  have hs := entry163_qp_split5 q (q ^ 2) hq2
  have hs' : qPochhammerInfinity q (q ^ 2) =
      qPochhammerInfinity q (q ^ 10) *
      qPochhammerInfinity (q ^ 3) (q ^ 10) *
      qPochhammerInfinity (q ^ 5) (q ^ 10) *
      qPochhammerInfinity (q ^ 7) (q ^ 10) *
      qPochhammerInfinity (q ^ 9) (q ^ 10) := by
    rw [hs]
    simp [Fin.prod_univ_succ, ← pow_mul, ← pow_succ', ← pow_add] <;> ring
  let K := entry163J (-(q ^ 9)) (-q) *
    entry163J (-(q ^ 3)) (-(q ^ 7))
  have hK : K * qPochhammerInfinity (q ^ 5) (q ^ 10) =
      entry163E (q ^ 10) ^ 2 * qPochhammerInfinity q (q ^ 2) := by
    dsimp [K]
    unfold entry163J ramanujanThetaProduct
    rw [show (-(q ^ 9)) * (-q) = q ^ 10 by ring,
      show (-(q ^ 3)) * (-(q ^ 7)) = q ^ 10 by ring, hs']
    simp only [neg_neg, entry163E]
    ring
  have hX := qPochhammerInfinity_even_odd q q hq
  rw [show q * q = q ^ 2 by ring] at hX
  change entry163E q =
    qPochhammerInfinity q (q ^ 2) * entry163E (q ^ 2) at hX
  have hZ := qPochhammerInfinity_even_odd (q ^ 5) (q ^ 5) hq5
  rw [show (q ^ 5) ^ 2 = q ^ 10 by ring,
    show q ^ 5 * q ^ 5 = q ^ 10 by ring] at hZ
  change entry163E (q ^ 5) =
    qPochhammerInfinity (q ^ 5) (q ^ 10) * entry163E (q ^ 10) at hZ
  change K * entry163E (q ^ 2) * entry163E (q ^ 5) =
    entry163E q * entry163E (q ^ 10) ^ 3
  linear_combination
    entry163E (q ^ 2) * entry163E (q ^ 10) * hK +
    K * entry163E (q ^ 2) * hZ - entry163E (q ^ 10) ^ 3 * hX

private theorem entry163_even_product (q : ℂ) (hq : ‖q‖ < 1) :
    entry163J (q ^ 4) (q ^ 6) * entry163J (q ^ 8) (q ^ 2) *
        entry163E (q ^ 2) * entry163E (q ^ 20) =
      entry163E (q ^ 4) * entry163E (q ^ 10) ^ 3 := by
  have hq2 : ‖q ^ 2‖ < 1 :=
    entry163_pow_norm_lt q hq 2 (by norm_num)
  have hq10 : ‖q ^ 10‖ < 1 :=
    entry163_pow_norm_lt q hq 10 (by norm_num)
  have hs := entry163_qp_split5 (-(q ^ 2)) (q ^ 2) hq2
  have hs' : qPochhammerInfinity (-(q ^ 2)) (q ^ 2) =
      qPochhammerInfinity (-(q ^ 2)) (q ^ 10) *
      qPochhammerInfinity (-(q ^ 4)) (q ^ 10) *
      qPochhammerInfinity (-(q ^ 6)) (q ^ 10) *
      qPochhammerInfinity (-(q ^ 8)) (q ^ 10) *
      qPochhammerInfinity (-(q ^ 10)) (q ^ 10) := by
    rw [hs]
    simp [Fin.prod_univ_succ, neg_mul, ← pow_mul, ← pow_add] <;> ring
  let K := entry163J (q ^ 4) (q ^ 6) * entry163J (q ^ 8) (q ^ 2)
  have hK : K * qPochhammerInfinity (-(q ^ 10)) (q ^ 10) =
      entry163E (q ^ 10) ^ 2 *
        qPochhammerInfinity (-(q ^ 2)) (q ^ 2) := by
    dsimp [K]
    unfold entry163J ramanujanThetaProduct
    rw [show q ^ 4 * q ^ 6 = q ^ 10 by ring,
      show q ^ 8 * q ^ 2 = q ^ 10 by ring, hs']
    simp only [entry163E]
    ring
  have hU := qPochhammerInfinity_mul_neg (q ^ 2) (q ^ 2) hq2
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hU
  change entry163E (q ^ 2) *
    qPochhammerInfinity (-(q ^ 2)) (q ^ 2) = entry163E (q ^ 4) at hU
  have hV := qPochhammerInfinity_mul_neg (q ^ 10) (q ^ 10) hq10
  rw [show (q ^ 10) ^ 2 = q ^ 20 by ring] at hV
  change entry163E (q ^ 10) *
    qPochhammerInfinity (-(q ^ 10)) (q ^ 10) = entry163E (q ^ 20) at hV
  change K * entry163E (q ^ 2) * entry163E (q ^ 20) =
    entry163E (q ^ 4) * entry163E (q ^ 10) ^ 3
  linear_combination
    entry163E (q ^ 2) * entry163E (q ^ 10) * hK -
    K * entry163E (q ^ 2) * hV + entry163E (q ^ 10) ^ 3 * hU

theorem entry163_euler_A (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    entry163E (q ^ 5) *
        (entry163E q ^ 4 * entry163E (q ^ 10) ^ 2 -
          entry163E (q ^ 2) ^ 2 * entry163E (q ^ 5) ^ 4) =
      -4 * q * entry163E q * entry163E (q ^ 2) *
        entry163E (q ^ 10) ^ 5 := by
  have h2 : ‖q ^ 2‖ < 1 :=
    entry163_pow_norm_lt q hq 2 (by norm_num)
  have h5 : ‖q ^ 5‖ < 1 :=
    entry163_pow_norm_lt q hq 5 (by norm_num)
  have h10 : ‖q ^ 10‖ < 1 :=
    entry163_pow_norm_lt q hq 10 (by norm_num)
  have h := entry163_raw_minus q hq0 hq
  have hj5 := entry163_J_minus_self (q ^ 5) h5
  rw [show (q ^ 5) ^ 2 = q ^ 10 by ring] at hj5
  rw [entry163_J_minus_self q hq, hj5] at h
  have hP := entry163_odd_product q hq
  let X := entry163E q
  let Y := entry163E (q ^ 2)
  let Z := entry163E (q ^ 5)
  let W := entry163E (q ^ 10)
  let K := entry163J (-(q ^ 9)) (-q) *
    entry163J (-(q ^ 3)) (-(q ^ 7))
  have hY : Y ≠ 0 := by
    change qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0
    exact eulerPochhammerInfinity_ne_zero (q ^ 2) h2
  have hW : W ≠ 0 := by
    change qPochhammerInfinity (q ^ 10) (q ^ 10) ≠ 0
    exact eulerPochhammerInfinity_ne_zero (q ^ 10) h10
  change (X ^ 2 / Y) ^ 2 - (Z ^ 2 / W) ^ 2 = -4 * q * K at h
  change K * Y * Z = X * W ^ 3 at hP
  have hh : X ^ 4 * W ^ 2 - Y ^ 2 * Z ^ 4 =
      -4 * q * K * Y ^ 2 * W ^ 2 := by
    field_simp [hY, hW] at h
    linear_combination h
  change Z * (X ^ 4 * W ^ 2 - Y ^ 2 * Z ^ 4) =
    -4 * q * X * Y * W ^ 5
  linear_combination Z * hh - 4 * q * Y * W ^ 2 * hP

private theorem entry163_euler_B_root
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    entry163E (q ^ 20) *
        (entry163E (q ^ 4) ^ 4 * entry163E (q ^ 10) ^ 2 -
          q ^ 2 * entry163E (q ^ 20) ^ 4 * entry163E (q ^ 2) ^ 2) =
      entry163E (q ^ 4) * entry163E (q ^ 2) *
        entry163E (q ^ 10) ^ 5 := by
  have h2 : ‖q ^ 2‖ < 1 :=
    entry163_pow_norm_lt q hq 2 (by norm_num)
  have h5 : ‖q ^ 5‖ < 1 :=
    entry163_pow_norm_lt q hq 5 (by norm_num)
  have h10 : ‖q ^ 10‖ < 1 :=
    entry163_pow_norm_lt q hq 10 (by norm_num)
  have h := entry163_raw_half q hq0 hq
  have hj5 := entry163_J_half_self (q ^ 5) h5
  rw [show (q ^ 5) ^ 2 = q ^ 10 by ring,
    show (q ^ 5) ^ 4 = q ^ 20 by ring] at hj5
  rw [entry163_J_half_self q hq, hj5] at h
  have hP := entry163_even_product q hq
  let U := entry163E (q ^ 4)
  let V := entry163E (q ^ 20)
  let Y := entry163E (q ^ 2)
  let W := entry163E (q ^ 10)
  let K := entry163J (q ^ 4) (q ^ 6) * entry163J (q ^ 8) (q ^ 2)
  have hY : Y ≠ 0 := by
    change qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0
    exact eulerPochhammerInfinity_ne_zero (q ^ 2) h2
  have hW : W ≠ 0 := by
    change qPochhammerInfinity (q ^ 10) (q ^ 10) ≠ 0
    exact eulerPochhammerInfinity_ne_zero (q ^ 10) h10
  change (2 * U ^ 2 / Y) ^ 2 -
      q ^ 2 * (2 * V ^ 2 / W) ^ 2 = 4 * K at h
  change K * Y * V = U * W ^ 3 at hP
  have hh : U ^ 4 * W ^ 2 - q ^ 2 * V ^ 4 * Y ^ 2 =
      K * Y ^ 2 * W ^ 2 := by
    field_simp [hY, hW] at h
    linear_combination h / 4
  change V * (U ^ 4 * W ^ 2 - q ^ 2 * V ^ 4 * Y ^ 2) =
    U * Y * W ^ 5
  linear_combination V * hh + Y * W ^ 2 * hP

theorem entry163_euler_B (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    entry163E (q ^ 10) *
        (entry163E (q ^ 2) ^ 4 * entry163E (q ^ 5) ^ 2 -
          q * entry163E (q ^ 10) ^ 4 * entry163E q ^ 2) =
      entry163E (q ^ 2) * entry163E q * entry163E (q ^ 5) ^ 5 := by
  rcases IsAlgClosed.exists_pow_nat_eq q (by norm_num : 0 < 2) with ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    intro hz
    apply hq0
    rw [← hr, hz]
    norm_num
  have hrnorm : ‖r‖ < 1 := by
    have hsq : ‖r‖ ^ 2 < 1 := by
      rw [← norm_pow, hr]
      exact hq
    have habs : |‖r‖| < 1 := (sq_lt_one_iff_abs_lt_one ‖r‖).mp hsq
    simpa [abs_of_nonneg (norm_nonneg r)] using habs
  have h := entry163_euler_B_root r hrnorm hr0
  have hr4 : r ^ 4 = q ^ 2 := by
    calc
      r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = q ^ 2 := by rw [hr]
  have hr10 : r ^ 10 = q ^ 5 := by
    calc
      r ^ 10 = (r ^ 2) ^ 5 := by ring
      _ = q ^ 5 := by rw [hr]
  have hr20 : r ^ 20 = q ^ 10 := by
    calc
      r ^ 20 = (r ^ 2) ^ 10 := by ring
      _ = q ^ 10 := by rw [hr]
  rw [hr20, hr4, hr10, hr] at h
  exact h

theorem entry163_phi (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    thetaPhi (-q) = entry163E q ^ 2 / entry163E (q ^ 2) := by
  have ht : thetaPhi (-q) = RNotes.ramanujanTheta (-q) (-q) := by
    unfold thetaPhi RNotes.ramanujanTheta
    apply tsum_congr
    intro n
    unfold ramanujanThetaTerm
    rw [← pow_add]
    congr 1
    have hsq : (thetaForwardExponent n : ℤ) + thetaBackwardExponent n = n^2 := by
      rw [thetaForwardExponent_cast, thetaBackwardExponent_cast]
      nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]
    have hn : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
      simpa only [pow_two] using (Int.natAbs_mul_self (a := n))
    exact_mod_cast (hn.trans hsq.symm)
  rw [ht, ← entry163_J_eq_theta (-q) (-q) (neg_ne_zero.mpr hq0)
    (neg_ne_zero.mpr hq0) (by
      rw [show (-q)*(-q) = q^2 by ring]
      exact entry163_pow_norm_lt q hq 2 (by norm_num))]
  exact entry163_J_minus_self q hq

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes
open RNotes.PartI.Chapter02.Euler251Lattice
open scoped BigOperators
theorem RamanujanLostNotebook.PartI.entry_1_6_1_p03 (q : ℂ) (hq : ‖q‖ < 1) (hden1 : q ≠ 0) (hden2 : (eulerF ((q ^ 10))) ≠ 0) (hden3 : (thetaPhi ((q ^ 5))) ≠ 0) (hden4 : (((thetaPhi (q)) ^ 2) - ((thetaPhi ((q ^ 5))) ^ 2)) ≠ 0) :
    (((eulerF ((q ^ 2))) ^ 3) / (q * ((eulerF ((q ^ 10))) ^ 3))) = ((((thetaPhi (q)) / (thetaPhi ((q ^ 5)))) * ((5 * ((thetaPhi ((q ^ 5))) ^ 2)) - ((thetaPhi (q)) ^ 2))) / (((thetaPhi (q)) ^ 2) - ((thetaPhi ((q ^ 5))) ^ 2))) := by
  have hn : ‖-q‖ < 1 := by simpa using hq
  have h5 := entry163_pow_norm_lt (-q) hn 5 (by norm_num)
  have h2 := entry163_pow_norm_lt (-q) hn 2 (by norm_num)
  have h10 := entry163_pow_norm_lt (-q) hn 10 (by norm_num)
  let X := entry163E (-q)
  let Y := entry163E (q^2)
  let Z := entry163E (-(q^5))
  let W := entry163E (q^10)
  have hX : X ≠ 0 := eulerPochhammerInfinity_ne_zero _ hn
  have hY : Y ≠ 0 := eulerPochhammerInfinity_ne_zero _ (by simpa using h2)
  have hZ : Z ≠ 0 := eulerPochhammerInfinity_ne_zero _ (by simpa using h5)
  have hW : W ≠ 0 := eulerPochhammerInfinity_ne_zero _ (by simpa using h10)
  have hA := entry163_euler_A (-q) hn (neg_ne_zero.mpr hden1)
  have hB := entry163_euler_B (-q) hn (neg_ne_zero.mpr hden1)
  simp only [show (-q)^2 = q^2 by ring, show (-q)^5 = -(q^5) by ring,
    show (-q)^10 = q^10 by ring] at hA hB
  change Z*(X^4*W^2-Y^2*Z^4) = -4*(-q)*X*Y*W^5 at hA
  change W*(Y^4*Z^2-(-q)*W^4*X^2) = Y*X*Z^5 at hB
  have hphi := entry163_phi (-q) hn (neg_ne_zero.mpr hden1)
  have hphi5 := entry163_phi (-(q^5)) (by simpa using h5)
    (neg_ne_zero.mpr (pow_ne_zero 5 hden1))
  simp only [neg_neg, show (-q)^2 = q^2 by ring] at hphi
  simp only [neg_neg, show (-(q^5))^2 = q^10 by ring] at hphi5
  change thetaPhi q = X^2/Y at hphi
  change thetaPhi (q^5) = Z^2/W at hphi5
  have hdiff : (X^2/Y)^2-(Z^2/W)^2 = 4*q*X*W^3/(Y*Z) := by
    field_simp [hY,hZ,hW]
    linear_combination hA
  have hnum : 5*(Z^2/W)^2-(X^2/Y)^2 = 4*Z*Y^3/(X*W) := by
    have hh : Z*(5*Y^2*Z^4-X^4*W^2) = 4*Y^2*Z^5-4*q*X*Y*W^5 := by
      linear_combination -hA
    have hh' : X*(5*Y^2*Z^4-X^4*W^2) = 4*Z*W*Y^5 := by
      have hz : Z*(X*(5*Y^2*Z^4-X^4*W^2)-4*Z*W*Y^5) = 0 := by
        linear_combination X*hh - 4*Y*hB
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hZ)
    field_simp [hX,hY,hW]
    linear_combination hh'
  change Y^3/(q*W^3) = _
  rw [hphi,hphi5,hnum,hdiff]
  field_simp [hX,hY,hZ,hW,hden1] <;> ring


end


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

open RNotes hiding ramanujanTheta

/-- The negative-`q` cleared identity
`φ(-q) + φ(-q^5) = 2 f(q^3,q^7) f(q^4,q^6) (q^4;q^20)_∞ (q^16;q^20)_∞ /
  (f(-q^4,-q^16) f(-q^8,-q^12))`, cross-multiplied. -/
private theorem negId (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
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
private theorem factorization (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    thetaPhi q + thetaPhi (q ^ 5) =
      2 * ramanujanTheta q (q ^ 9) *
        qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20) /
          (qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20)) := by
  have h := negId (-q) (neg_ne_zero.2 hq0) (by rwa [norm_neg])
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

open RamanujanLostNotebook.PartI
open RNotes hiding ramanujanTheta
theorem solution (t : ℂ) (ht : t.re < 0) :
    ((thetaPhi ((Complex.exp (t)))) + (thetaPhi (((Complex.exp (t)) ^ 5)))) = (((2 * ((Complex.exp ((t / 5))) ^ 4)) * (ramanujanTheta ((Complex.exp (t))) (((Complex.exp (t)) ^ 9)))) / (ch1R ((4 * t)))) := by
  let q : ℂ := Complex.exp t
  have hq : ‖q‖ < 1 := by
    dsimp [q]
    rw [Complex.norm_exp]
    exact Real.exp_lt_one_iff.mpr ht
  have hexp (n : ℕ) : Complex.exp ((n : ℂ) * t) = q ^ n := by
    dsimp [q]
    rw [Complex.exp_nat_mul]
  have h5 : Complex.exp (5 * t) = q ^ 5 := by simpa using hexp 5
  have h9 : Complex.exp (9 * t) = q ^ 9 := by simpa using hexp 9
  have h20 : Complex.exp (20 * t) = q ^ 20 := by simpa using hexp 20
  have h4t : Complex.exp (4 * t) = q ^ 4 := by simpa using hexp 4
  have h8t : Complex.exp (8 * t) = q ^ 8 := by simpa using hexp 8
  have h12t : Complex.exp (12 * t) = q ^ 12 := by simpa using hexp 12
  have h16t : Complex.exp (16 * t) = q ^ 16 := by simpa using hexp 16
  have e20 : Complex.exp (5 * (4 * t)) = q ^ 20 := by
    rw [show 5 * (4 * t) = (20 : ℂ) * t by ring]
    exact h20
  have e16 : Complex.exp (4 * (4 * t)) = q ^ 16 := by
    rw [show 4 * (4 * t) = (16 : ℂ) * t by ring]
    exact h16t
  have e8 : Complex.exp (2 * (4 * t)) = q ^ 8 := by
    rw [show 2 * (4 * t) = (8 : ℂ) * t by ring]
    exact h8t
  have e12 : Complex.exp (3 * (4 * t)) = q ^ 12 := by
    rw [show 3 * (4 * t) = (12 : ℂ) * t by ring]
    exact h12t
  have hr : Complex.exp (4 * t / 5) = (Complex.exp (t / 5)) ^ 4 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hR : ch1R (4 * t) =
      Complex.exp (4 * t / 5) *
        (qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20)) /
          (qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20)) := by
    unfold ch1R
    rw [h4t, e16, e20, e8, e12]
  have hf := factorization q (Complex.exp_ne_zero t) hq
  have hA : qPochInf (q ^ 4) (q ^ 20) ≠ 0 := by
    change RNotes.qPochhammerInfinity (q ^ 4) (q ^ 20) ≠ 0
    apply qPochhammerInfinity_ne_zero_of_norm_lt_one
    · rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    · rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hB : qPochInf (q ^ 8) (q ^ 20) ≠ 0 := by
    change RNotes.qPochhammerInfinity (q ^ 8) (q ^ 20) ≠ 0
    apply qPochhammerInfinity_ne_zero_of_norm_lt_one
    · rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    · rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hC : qPochInf (q ^ 12) (q ^ 20) ≠ 0 := by
    change RNotes.qPochhammerInfinity (q ^ 12) (q ^ 20) ≠ 0
    apply qPochhammerInfinity_ne_zero_of_norm_lt_one
    · rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    · rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hD : qPochInf (q ^ 16) (q ^ 20) ≠ 0 := by
    change RNotes.qPochhammerInfinity (q ^ 16) (q ^ 20) ≠ 0
    apply qPochhammerInfinity_ne_zero_of_norm_lt_one
    · rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    · rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  change thetaPhi q + thetaPhi (q ^ 5) =
    2 * (Complex.exp (t / 5)) ^ 4 * ramanujanTheta q (q ^ 9) / ch1R (4 * t)
  rw [hR, hr]
  rw [hf]
  field_simp [hA, hB, hC, hD]

