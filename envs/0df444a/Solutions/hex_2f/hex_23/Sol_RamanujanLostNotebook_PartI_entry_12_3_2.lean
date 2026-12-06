-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_12_3_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T20:23:17.488055+00:00
-- url     : https://prove2.me/submissions/db633ee2-6034-43ca-afe5-81ef787b70f7

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_f8.hex_76.Def_RNotes_PartI_Chapter12_Entry_12_3_2
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_12_3_2`

Title: Difference of quadratic q-series equals a theta product quotient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.3.2, p. 265, eq. (12.3.2).
Follows from: `RNotes.PartI.Chapter12.Entry_12_3_2.entry_12_3_2 (q a) (h : Domain q a)`, display (12.3.2); `Domain q a` is `‖q‖ < 1 ∧ q ≠ 0 ∧ a ≠ 0 ∧ ∀ k : ℤ, a ≠ -(q ^ k)`. Note: do not use the Statements.lean definition of the same name: it writes `p := qPochhammerFactor`, a single factor `1 - a * q ^ n`, where the book has a finite product, so it is not the identity the entry theorem proves.
Difference: missing hypothesis: rnote `Domain` requires `q ≠ 0` and the node does not assume it, so the case `q = 0` must be handled directly; the remaining parts of `Domain` (`a ≠ -(q ^ k)` for all `k : ℤ`, from `hd2`) follow from the node's nonvanishing hypotheses.
Difference: the node adds `Summable` conjuncts for its series; the rnote theorem is only the `tsum` equation, so summability must be proved separately.
Difference: argument forms `-(q ^ 2 / a)`, `-(a * q)`, `-(q / a)` in rnote versus `(-(q ^ 2)) / a`, `(-a) * q`, `(-q) / a` in the node.
Difference: rnote `poch` (`RNotes.PartI.Chapter12.PF.poch`) is the recursive `RNotes.Upstream.finiteQPoch`; platform `qPoch` is a `Finset.range` product; they are equal by `RNotes.finiteQPoch_eq_prod_range`.
Difference: rnote `pinf` is `qPochhammerInfinity`, the same product as platform `qPochInf` (name only).
Difference: rnote `ramPhi`/`ramPsi` (namespace `RNotes.PartI.Chapter12.PF`) have the same formulas as platform `thetaPhi`/`thetaPsi` (name only).
-/
namespace RamanujanLostNotebook.PartI

open scoped BigOperators

private theorem entry1232_qPoch_eq_finite (c Q : ℂ) (n : ℕ) :
    qPoch c Q n = RNotes.Upstream.finiteQPoch c Q n :=
  (RNotes.finiteQPoch_eq_prod_range c Q n).symm

private theorem entry1232_prefix_ne_zero (c Q : ℂ)
    (h : ∀ n : ℕ, qPoch c Q (n + 1) ≠ 0) :
    ∀ n : ℕ, RNotes.Upstream.finiteQPoch c Q n ≠ 0 := by
  intro n
  cases n with
  | zero => simp
  | succ n =>
    simpa only [entry1232_qPoch_eq_finite, Nat.succ_eq_add_one] using h n

private theorem entry1232_factor_ne_zero (c q : ℂ) (hq : ‖q‖ < 1)
    (hc : qPochInf c q ≠ 0) (n : ℕ) :
    1 - c * q ^ n ≠ 0 := by
  have hfin : ∀ m : ℕ, RNotes.Upstream.finiteQPoch c q m ≠ 0 := by
    intro m hm
    apply hc
    change RNotes.qPochhammerInfinity c q = 0
    rw [RNotes.qPochhammerInfinity_eq_finite_mul_shift c q hq m, hm, zero_mul]
  exact (RNotes.finiteQPoch_ne_zero_iff_factors c q).mp hfin n

private theorem entry1232_summable (q u v : ℂ) (hq : ‖q‖ < 1)
    (e : ℕ → ℕ) (he : ∀ n : ℕ, n ≤ e n) (i j : ℕ)
    (hu : ∀ n : ℕ, RNotes.Upstream.finiteQPoch u (q ^ 2) n ≠ 0)
    (hv : ∀ n : ℕ, RNotes.Upstream.finiteQPoch v (q ^ 2) n ≠ 0) :
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch q (q ^ 2) n *
      q ^ (e n) / (qPoch u (q ^ 2) (n + i) * qPoch v (q ^ 2) (n + j))) := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  obtain ⟨C, hC⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound q (q ^ 2) hQ
  obtain ⟨A, hA⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      u (q ^ 2) hQ
      (RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch u (q ^ 2) hQ hu)
  obtain ⟨B, hB⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      v (q ^ 2) hQ
      (RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch v (q ^ 2) hQ hv)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hmajor : Summable (fun n : ℕ => (C * (A * B)) * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (C * (A * B))
  apply hmajor.of_norm_bounded
  intro n
  have hp : ‖q‖ ^ (e n) ≤ ‖q‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (he n)
  have hab :
      ‖(RNotes.Upstream.finiteQPoch u (q ^ 2) (n + i))⁻¹‖ *
        ‖(RNotes.Upstream.finiteQPoch v (q ^ 2) (n + j))⁻¹‖ ≤ A * B :=
    mul_le_mul (hA (n + i)) (hB (n + j)) (norm_nonneg _) hA0
  simp only [entry1232_qPoch_eq_finite, div_eq_mul_inv, mul_inv,
    norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc
    _ ≤ (C * ‖q‖ ^ n) * (A * B) := by
      exact mul_le_mul
        (mul_le_mul (hC n) hp (pow_nonneg (norm_nonneg q) _) hC0)
        hab (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg hC0 (pow_nonneg (norm_nonneg q) n))
    _ = (C * (A * B)) * ‖q‖ ^ n := by ring

private theorem entry1232_qPochInf_zero_base (c : ℂ) :
    qPochInf c 0 = 1 - c := by
  change RNotes.qPochhammerInfinity c 0 = 1 - c
  rw [RNotes.qPochhammerInfinity_eq_finite_mul_shift c 0 (by simp) 1]
  simp [RNotes.finiteQPoch_eq_prod_range, RNotes.qPochhammerInfinity,
    RNotes.qPochhammerFactor]

private theorem entry1232_thetaPhi_zero : thetaPhi 0 = 1 := by
  unfold thetaPhi
  rw [tsum_eq_sum (s := ({0} : Finset ℤ))]
  · simp
  · intro n hn
    have hn0 : n ≠ 0 := by simpa using hn
    have hnat : n.natAbs ≠ 0 := by simpa using hn0
    exact zero_pow (pow_ne_zero 2 hnat)

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators
theorem solution (q : ℂ) (hq : ‖q‖ < 1) (a : ℂ) (ha : a ≠ 0)
    (hd0 : ∀ n : ℕ, ((qPoch ((-a)) ((q ^ 2)) ((n + 1))) * (qPoch (((-(q ^ 2)) / a)) ((q ^ 2)) (n))) ≠ 0)
    (hd1 : ∀ n : ℕ, ((qPoch (((-a) * q)) ((q ^ 2)) ((n + 1))) * (qPoch (((-q) / a)) ((q ^ 2)) ((n + 1)))) ≠ 0)
    (hd2 : ((qPochInf ((-a)) (q)) * (qPochInf (((-q) / a)) (q))) ≠ 0) :
    let s0 : ℕ → ℂ := fun n => (((((-1 : ℂ) ^ n) * (qPoch (q) ((q ^ 2)) (n))) * (q ^ (n ^ 2))) / ((qPoch ((-a)) ((q ^ 2)) ((n + 1))) * (qPoch (((-(q ^ 2)) / a)) ((q ^ 2)) (n))))
    let s1 : ℕ → ℂ := fun n => (((((-1 : ℂ) ^ n) * (qPoch (q) ((q ^ 2)) (n))) * (q ^ ((n + 1) ^ 2))) / ((qPoch (((-a) * q)) ((q ^ 2)) ((n + 1))) * (qPoch (((-q) / a)) ((q ^ 2)) ((n + 1)))))
    Summable s0 ∧ Summable s1 ∧
      ((∑' n : ℕ, s0 n) - ((1 + (1 / a)) * (∑' n : ℕ, s1 n))) = (((qPochInf (q) ((q ^ 2))) * (thetaPhi ((-q)))) / ((qPochInf ((-a)) (q)) * (qPochInf (((-q) / a)) (q)))) := by
  dsimp only
  have hsq (n : ℕ) : n ≤ n ^ 2 := by
    simpa only [pow_two] using Nat.le_mul_self n
  refine ⟨?_, ?_, ?_⟩
  · have hu := entry1232_prefix_ne_zero (-a) (q ^ 2)
      (fun n => left_ne_zero_of_mul (hd0 n))
    have hv : ∀ n : ℕ, RNotes.Upstream.finiteQPoch ((-(q ^ 2)) / a) (q ^ 2) n ≠ 0 := by
      intro n
      rw [← entry1232_qPoch_eq_finite]
      exact right_ne_zero_of_mul (hd0 n)
    simpa only [Nat.add_zero] using
      entry1232_summable q (-a) ((-(q ^ 2)) / a) hq
        (fun n => n ^ 2) hsq 1 0 hu hv
  · have hu := entry1232_prefix_ne_zero ((-a) * q) (q ^ 2)
      (fun n => left_ne_zero_of_mul (hd1 n))
    have hv := entry1232_prefix_ne_zero ((-q) / a) (q ^ 2)
      (fun n => right_ne_zero_of_mul (hd1 n))
    exact entry1232_summable q ((-a) * q) ((-q) / a) hq
      (fun n => (n + 1) ^ 2)
      (fun n => (Nat.le_succ n).trans (hsq (n + 1))) 1 1 hu hv
  · by_cases hq0 : q = 0
    · subst q
      have hs0 :
          (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch 0 0 n * (0 : ℂ) ^ (n ^ 2) /
            (qPoch (-a) 0 (n + 1) * qPoch 0 0 n)) = 1 / (1 + a) := by
        rw [tsum_eq_sum (s := ({0} : Finset ℕ))]
        · simp [qPoch, sub_neg_eq_add]
        · intro n hn
          have hn0 : n ≠ 0 := by simpa using hn
          have hpow : n ^ 2 ≠ 0 := pow_ne_zero 2 hn0
          simp [zero_pow hpow]
      have hs1 :
          (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch 0 0 n * (0 : ℂ) ^ ((n + 1) ^ 2) /
            (qPoch 0 0 (n + 1) * qPoch 0 0 (n + 1))) = 0 := by
        have hz (n : ℕ) : (0 : ℂ) ^ ((n + 1) ^ 2) = 0 :=
          zero_pow (pow_ne_zero 2 (by omega))
        simp only [hz, mul_zero, zero_div, tsum_zero]
      simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div, mul_zero,
        hs0, hs1, entry1232_qPochInf_zero_base, entry1232_thetaPhi_zero,
        sub_zero, sub_neg_eq_add, mul_one, one_mul]
    · have haInf : qPochInf (-a) q ≠ 0 := left_ne_zero_of_mul hd2
      have hbInf : qPochInf ((-q) / a) q ≠ 0 := right_ne_zero_of_mul hd2
      have hdom : RNotes.PartI.Chapter12.Entry_12_3_2.Domain q a := by
        refine ⟨hq, hq0, ha, ?_⟩
        intro k hk
        cases k with
        | ofNat n =>
          cases n with
          | zero =>
            have ha1 : a = -1 := by simpa using hk
            exact (entry1232_factor_ne_zero (-a) q hq haInf 0) (by simp [ha1])
          | succ n =>
            have he : a = -(q ^ (n + 1)) := by
              calc
                a = -(q ^ ((n + 1 : ℕ) : ℤ)) := hk
                _ = -(q ^ (n + 1)) := by rw [zpow_natCast]
            have hm : (-q) * q ^ n = a := by
              rw [he, pow_succ]
              ring
            apply entry1232_factor_ne_zero ((-q) / a) q hq hbInf n
            rw [div_mul_eq_mul_div, hm, div_self ha, sub_self]
        | negSucc n =>
          have he : a = -((q ^ (n + 1))⁻¹) := by
            rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega,
              zpow_neg, zpow_natCast] at hk
            exact hk
          apply entry1232_factor_ne_zero (-a) q hq haInf (n + 1)
          rw [he, neg_neg, inv_mul_cancel₀ (pow_ne_zero _ hq0), sub_self]
      have he := RNotes.PartI.Chapter12.Entry_12_3_2.entry_12_3_2 q a hdom
      simp only [entry1232_qPoch_eq_finite, neg_div, neg_mul]
      exact he
