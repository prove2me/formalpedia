-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_1_6_1_p01
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-08T22:43:39.887496+00:00
-- url     : https://prove2.me/submissions/40b6f7fa-1aaa-4f1e-87c1-0439e0def4fb

import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_ad.hex_70.Def_RNotes_PartI_Chapter02_Euler251Lattice
import Definitions.hex_89.hex_9b.Def_RNotes_PartI_Chapter12_PFNotation
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Definitions.hex_b8.hex_9e.Def_RNotes_PartII_Chapter06_Entry_6_3_7_SearsAugmentation
import Definitions.hex_71.hex_b3.Def_RNotes_Foundation_JacobiWeightedCubeDissection
import Mathlib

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
    entry163J a b = ramanujanTheta a b := by
  change ramanujanThetaProduct a b = ramanujanTheta a b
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
  have hJ1 : entry163J (-q) (-q) = ramanujanTheta (-q) (-q) :=
    entry163_J_eq_theta (-q) (-q)
      (neg_ne_zero.mpr hq0) (neg_ne_zero.mpr hq0)
      (by simpa [show (-q) * (-q) = q ^ 2 by ring] using hq2)
  have hJ5 :
      entry163J (-(q ^ 5)) (-(q ^ 5)) =
        ramanujanTheta (-(q ^ 5)) (-(q ^ 5)) :=
    entry163_J_eq_theta (-(q ^ 5)) (-(q ^ 5))
      (neg_ne_zero.mpr (pow_ne_zero 5 hq0))
      (neg_ne_zero.mpr (pow_ne_zero 5 hq0))
      (by
        simpa [show (-(q ^ 5)) * (-(q ^ 5)) = q ^ 10 by ring] using hq10)
  have hJ91 :
      entry163J (-(q ^ 9)) (-q) = ramanujanTheta (-(q ^ 9)) (-q) :=
    entry163_J_eq_theta (-(q ^ 9)) (-q)
      (neg_ne_zero.mpr (pow_ne_zero 9 hq0)) (neg_ne_zero.mpr hq0)
      (by simpa [show (-(q ^ 9)) * (-q) = q ^ 10 by ring] using hq10)
  have hJ37 :
      entry163J (-(q ^ 3)) (-(q ^ 7)) =
        ramanujanTheta (-(q ^ 3)) (-(q ^ 7)) :=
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
  have hJ2 : entry163J (q ^ 2) 1 = ramanujanTheta (q ^ 2) 1 :=
    entry163_J_eq_theta (q ^ 2) 1 (pow_ne_zero 2 hq0) one_ne_zero
      (by simpa using hq2)
  have hJ10 : entry163J (q ^ 10) 1 = ramanujanTheta (q ^ 10) 1 :=
    entry163_J_eq_theta (q ^ 10) 1 (pow_ne_zero 10 hq0) one_ne_zero
      (by simpa using hq10)
  have hJ46 :
      entry163J (q ^ 4) (q ^ 6) = ramanujanTheta (q ^ 4) (q ^ 6) :=
    entry163_J_eq_theta (q ^ 4) (q ^ 6)
      (pow_ne_zero 4 hq0) (pow_ne_zero 6 hq0)
      (by simpa [show q ^ 4 * q ^ 6 = q ^ 10 by ring] using hq10)
  have hJ82 :
      entry163J (q ^ 8) (q ^ 2) = ramanujanTheta (q ^ 8) (q ^ 2) :=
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
  have ht : thetaPhi (-q) = ramanujanTheta (-q) (-q) := by
    unfold thetaPhi ramanujanTheta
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
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_1_6_1_p01`

Title: Editorial degree-five phi difference.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Theorem 1.6.1, p. 27, eq. (i).
Follows from: only in part, from the degree-five theta/Euler identities in `entry_1_6_1_p03` (`entry163_phi`, `entry163_euler_A/B`) plus `thetaChi q = eulerF (-q) / eulerF (q^2)`.
-/
namespace RamanujanLostNotebook.PartI

open RNotes

/-- `thetaPhi 0 = 1`: only the `n = 0` term survives. -/
private theorem thetaPhi_zero : thetaPhi 0 = 1 := by
  unfold thetaPhi
  rw [tsum_eq_sum (s := ({0} : Finset ℤ))]
  · simp
  · intro n hn
    have hn0 : n ≠ 0 := by simpa using hn
    have hnat : n.natAbs ≠ 0 := by simpa using hn0
    exact zero_pow (pow_ne_zero 2 hnat)

/-- `thetaChi 0 = 1`. -/
private theorem thetaChi_zero : thetaChi 0 = 1 := by
  unfold thetaChi qPochInf
  simp

/-- `eulerF 0 = 1`. -/
private theorem eulerF_zero : eulerF 0 = 1 := by
  unfold eulerF qPochInf
  simp

/-- `thetaChi q = eulerF (-q) / eulerF (q^2)`. -/
private theorem thetaChi_eq (q : ℂ) (hq : ‖q‖ < 1) :
    thetaChi q = entry163E (-q) / entry163E (q^2) := by
  have hq2 : ‖-q‖ < 1 := by simpa using hq
  have h := qPochhammerInfinity_even_odd (-q) (-q) hq2
  rw [show (-q)^2 = q^2 by ring] at h
  have hne : qPochhammerInfinity (q^2) (q^2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q^2) (by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num))
  change qPochhammerInfinity (-q) (q^2) =
    qPochhammerInfinity (-q) (-q) / qPochhammerInfinity (q^2) (q^2)
  rw [eq_div_iff hne, h]
  ring

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes
theorem solution (q : ℂ) (hq : ‖q‖ < 1) (hden1 : (thetaChi (q)) ≠ 0) :
    (((thetaPhi (q)) ^ 2) - (5 * ((thetaPhi ((q ^ 5))) ^ 2))) = ((((-4) * ((eulerF ((q ^ 2))) ^ 2)) * (thetaChi ((q ^ 5)))) / (thetaChi (q))) := by
  by_cases hq0 : q = 0
  · subst hq0
    simp [thetaPhi_zero, thetaChi_zero, eulerF_zero]
    norm_num
  · have hn : ‖-q‖ < 1 := by simpa using hq
    have h2 := entry163_pow_norm_lt (-q) hn 2 (by norm_num)
    have h5 := entry163_pow_norm_lt (-q) hn 5 (by norm_num)
    have h10 := entry163_pow_norm_lt (-q) hn 10 (by norm_num)
    let X := entry163E (-q)
    let Y := entry163E (q^2)
    let Z := entry163E (-(q^5))
    let W := entry163E (q^10)
    have hX : X ≠ 0 := eulerPochhammerInfinity_ne_zero _ hn
    have hY : Y ≠ 0 := eulerPochhammerInfinity_ne_zero _ (by simpa using h2)
    have hZ : Z ≠ 0 := eulerPochhammerInfinity_ne_zero _ (by simpa using h5)
    have hW : W ≠ 0 := eulerPochhammerInfinity_ne_zero _ (by simpa using h10)
    have hA := entry163_euler_A (-q) hn (neg_ne_zero.mpr hq0)
    have hB := entry163_euler_B (-q) hn (neg_ne_zero.mpr hq0)
    simp only [show (-q)^2 = q^2 by ring, show (-q)^5 = -(q^5) by ring,
      show (-q)^10 = q^10 by ring] at hA hB
    change Z*(X^4*W^2-Y^2*Z^4) = -4*(-q)*X*Y*W^5 at hA
    change W*(Y^4*Z^2-(-q)*W^4*X^2) = Y*X*Z^5 at hB
    have hphi := entry163_phi (-q) hn (neg_ne_zero.mpr hq0)
    have hphi5 := entry163_phi (-(q^5)) (by simpa using h5)
      (neg_ne_zero.mpr (pow_ne_zero 5 hq0))
    simp only [neg_neg, show (-q)^2 = q^2 by ring] at hphi
    simp only [neg_neg, show (-(q^5))^2 = q^10 by ring] at hphi5
    change thetaPhi q = X^2/Y at hphi
    change thetaPhi (q^5) = Z^2/W at hphi5
    have hchi := thetaChi_eq q hq
    have hchi5 := thetaChi_eq (q^5) (by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num))
    rw [show (q^5)^2 = q^10 by ring] at hchi5
    change thetaChi q = X/Y at hchi
    change thetaChi (q^5) = Z/W at hchi5
    have hnum : 5*(Z^2/W)^2-(X^2/Y)^2 = 4*Z*Y^3/(X*W) := by
      have hh : Z*(5*Y^2*Z^4-X^4*W^2) = 4*Y^2*Z^5-4*q*X*Y*W^5 := by
        linear_combination -hA
      have hh' : X*(5*Y^2*Z^4-X^4*W^2) = 4*Z*W*Y^5 := by
        have hz : Z*(X*(5*Y^2*Z^4-X^4*W^2)-4*Z*W*Y^5) = 0 := by
          linear_combination X*hh - 4*Y*hB
        exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hZ)
      field_simp [hX,hY,hW]
      linear_combination hh'
    have hL : (X^2/Y)^2 - 5*(Z^2/W)^2 = -4*Z*Y^3/(X*W) := by
      linear_combination -hnum
    rw [hphi, hphi5, hchi, hchi5]
    change ((X^2/Y)^2 - 5*(Z^2/W)^2) = -4*Y^2*(Z/W)/(X/Y)
    rw [hL]
    field_simp [hX,hY,hZ,hW,hq0] <;> ring

