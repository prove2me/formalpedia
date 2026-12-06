-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_12_3_5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:01:36.770656+00:00
-- url     : https://prove2.me/submissions/5ae780f5-9e4f-490a-a9e9-62cd706c2163

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_ca.hex_41.Def_RNotes_PartI_Chapter12_Entry_12_3_5
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_12_3_5`

Title: Cubic dissection with three unilateral series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.3.5, p. 268, eq. (12.3.10).
Follows from: `RNotes.PartI.Chapter12.Entry_12_3_5.entry_12_3_5 (q a) (h : Domain q a)`, display (12.3.10); `Domain q a` is `‖q‖ < 1 ∧ q ≠ 0 ∧ a ≠ 0 ∧ ∀ k : ℤ, a ≠ -(q ^ k)`. Note: do not use the Statements.lean definition of the same name: it writes `p := qPochhammerFactor`, a single factor `1 - a * q ^ n`, where the book has a finite product, so it is not the identity the entry theorem proves.
Difference: missing hypothesis: rnote `Domain` requires `q ≠ 0` and the node does not assume it, so the case `q = 0` must be handled directly; the remaining parts of `Domain` (`a ≠ -(q ^ k)` for all `k : ℤ`, from `hd3`) follow from the node's nonvanishing hypotheses.
Difference: the node adds `Summable` conjuncts for its series; the rnote theorem is only the `tsum` equation, so summability must be proved separately.
Difference: rnote writes `1 / a * (∑' ...)`, the node `(∑' ...) / a`; argument forms `-(q ^ 3 / a)` versus `(-(q ^ 3)) / a` and similar.
Difference: rnote `poch` (`RNotes.PartI.Chapter12.PF.poch`) is the recursive `RNotes.Upstream.finiteQPoch`; platform `qPoch` is a `Finset.range` product; they are equal by `RNotes.finiteQPoch_eq_prod_range`.
Difference: rnote `pinf` is `qPochhammerInfinity`, the same product as platform `qPochInf` (name only).
-/
namespace RamanujanLostNotebook.PartI

private theorem entry1235_qPoch_eq (x Q : ℂ) (n : ℕ) :
    qPoch x Q n = RNotes.Upstream.finiteQPoch x Q n :=
  (RNotes.finiteQPoch_eq_prod_range x Q n).symm

private theorem entry1235_qPochInf_eq (x Q : ℂ) :
    qPochInf x Q = RNotes.qPochhammerInfinity x Q := rfl

private theorem entry1235_prefix_ne_zero {x Q : ℂ}
    (h : ∀ n : ℕ, qPoch x Q (n + 1) ≠ 0) :
    ∀ n : ℕ, RNotes.Upstream.finiteQPoch x Q n ≠ 0 := by
  intro n
  cases n with
  | zero => simp [RNotes.Upstream.finiteQPoch_zero]
  | succ n =>
      simpa only [entry1235_qPoch_eq, Nat.succ_eq_add_one] using h n

private theorem entry1235_inf_factor_ne_zero {x q : ℂ}
    (hq : ‖q‖ < 1) (h : qPochInf x q ≠ 0) (n : ℕ) :
    1 - x * q ^ n ≠ 0 := by
  have hf : ∀ m : ℕ, RNotes.Upstream.finiteQPoch x q m ≠ 0 := by
    intro m hm
    apply h
    rw [entry1235_qPochInf_eq,
      RNotes.qPochhammerInfinity_eq_finite_mul_shift x q hq m, hm, zero_mul]
  exact RNotes.qPochhammerFactor_ne_zero_of_finiteQPoch x q hf n

private theorem entry1235_summable_first (q x y : ℂ)
    (hQ : ‖q ^ 3‖ < 1)
    (hd : ∀ n : ℕ, qPoch x (q ^ 3) (n + 1) *
      qPoch y (q ^ 3) n ≠ 0) :
    Summable (fun n : ℕ => q ^ (3 * n ^ 2) /
      (qPoch x (q ^ 3) (n + 1) * qPoch y (q ^ 3) n)) := by
  have hx : ∀ n : ℕ, RNotes.Upstream.finiteQPoch x (q ^ 3) n ≠ 0 :=
    entry1235_prefix_ne_zero (fun n h => hd n (by rw [h, zero_mul]))
  have hy : ∀ n : ℕ, RNotes.Upstream.finiteQPoch y (q ^ 3) n ≠ 0 := by
    intro n
    have hh : qPoch y (q ^ 3) n ≠ 0 := fun h => hd n (by rw [h, mul_zero])
    simpa only [entry1235_qPoch_eq] using hh
  have hs := RNotes.PartII.Chapter07.Entry_7_2_1.quotientKernel_summable
    (1 : ℂ) x y (q ^ 3) (fun n => n ^ 2) (fun n => n + 1) (fun n => n)
    hQ hx hy (fun _ => le_rfl)
  refine hs.congr ?_
  intro n
  simp only [RNotes.PartII.Chapter07.Entry_7_2_1.quotientKernel,
    one_pow, one_mul, entry1235_qPoch_eq, ← pow_mul]

private theorem entry1235_summable_shift (q x y : ℂ)
    (hQ : ‖q ^ 3‖ < 1)
    (hd : ∀ n : ℕ, qPoch x (q ^ 3) (n + 1) *
      qPoch y (q ^ 3) (n + 1) ≠ 0) :
    Summable (fun n : ℕ => q ^ (3 * n ^ 2 + 3 * n + 1) /
      (qPoch x (q ^ 3) (n + 1) * qPoch y (q ^ 3) (n + 1))) := by
  have hx : ∀ n : ℕ, RNotes.Upstream.finiteQPoch x (q ^ 3) n ≠ 0 :=
    entry1235_prefix_ne_zero (fun n h => hd n (by rw [h, zero_mul]))
  have hy : ∀ n : ℕ, RNotes.Upstream.finiteQPoch y (q ^ 3) n ≠ 0 :=
    entry1235_prefix_ne_zero (fun n h => hd n (by rw [h, mul_zero]))
  have hs := RNotes.PartII.Chapter07.Entry_7_2_1.quotientKernel_summable
    (1 : ℂ) x y (q ^ 3) (fun n => n ^ 2 + n) (fun n => n + 1)
    (fun n => n + 1) hQ hx hy (by intro n; omega)
  refine (hs.mul_left q).congr ?_
  intro n
  simp only [RNotes.PartII.Chapter07.Entry_7_2_1.quotientKernel,
    one_pow, one_mul, entry1235_qPoch_eq]
  rw [← pow_mul q 3 (n ^ 2 + n), Nat.mul_add, pow_succ q (3 * n ^ 2 + 3 * n)]
  ring

private theorem entry1235_inf_at_zero (x : ℂ) :
    qPochInf x 0 = 1 - x := by
  rw [entry1235_qPochInf_eq,
    RNotes.qPochhammerInfinity_eq_finite_mul_shift x 0 (by simp) 1]
  simp [RNotes.Upstream.finiteQPoch_succ, RNotes.Upstream.finiteQPoch_zero,
    RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]

private theorem entry1235_first_at_zero (f : ℕ → ℂ) :
    (∑' n : ℕ, (0 : ℂ) ^ (3 * n ^ 2) / f n) = 1 / f 0 := by
  calc
    _ = (∑' n : ℕ, (if n = 0 then 1 / f 0 else 0)) := by
      apply tsum_congr
      intro n
      cases n with
      | zero => simp
      | succ n =>
          have hn : 3 * (Nat.succ n) ^ 2 ≠ 0 := by positivity
          rw [zero_pow hn, zero_div, if_neg (Nat.succ_ne_zero n)]
    _ = _ := by rw [tsum_ite_eq]

private theorem entry1235_shift_at_zero (f : ℕ → ℂ) :
    (∑' n : ℕ, (0 : ℂ) ^ (3 * n ^ 2 + 3 * n + 1) / f n) = 0 := by
  calc
    _ = (∑' _n : ℕ, (0 : ℂ)) := by
      apply tsum_congr
      intro n
      rw [zero_pow (Nat.succ_ne_zero (3 * n ^ 2 + 3 * n)), zero_div]
    _ = _ := tsum_zero

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) (a : ℂ) (ha : a ≠ 0)
    (hd0 : ∀ n : ℕ, ((qPoch ((-a)) ((q ^ 3)) ((n + 1))) * (qPoch (((-(q ^ 3)) / a)) ((q ^ 3)) (n))) ≠ 0)
    (hd1 : ∀ n : ℕ, ((qPoch (((-a) * q)) ((q ^ 3)) ((n + 1))) * (qPoch (((-(q ^ 2)) / a)) ((q ^ 3)) ((n + 1)))) ≠ 0)
    (hd2 : ∀ n : ℕ, ((qPoch (((-q) / a)) ((q ^ 3)) ((n + 1))) * (qPoch (((-a) * (q ^ 2))) ((q ^ 3)) ((n + 1)))) ≠ 0)
    (hd3 : (((qPochInf ((q ^ 3)) ((q ^ 3))) * (qPochInf ((-a)) (q))) * (qPochInf (((-q) / a)) (q))) ≠ 0) :
    let s0 : ℕ → ℂ := fun n => ((q ^ (3 * (n ^ 2))) / ((qPoch ((-a)) ((q ^ 3)) ((n + 1))) * (qPoch (((-(q ^ 3)) / a)) ((q ^ 3)) (n))))
    let s1 : ℕ → ℂ := fun n => ((q ^ (((3 * (n ^ 2)) + (3 * n)) + 1)) / ((qPoch (((-a) * q)) ((q ^ 3)) ((n + 1))) * (qPoch (((-(q ^ 2)) / a)) ((q ^ 3)) ((n + 1)))))
    let s2 : ℕ → ℂ := fun n => ((q ^ (((3 * (n ^ 2)) + (3 * n)) + 1)) / ((qPoch (((-q) / a)) ((q ^ 3)) ((n + 1))) * (qPoch (((-a) * (q ^ 2))) ((q ^ 3)) ((n + 1)))))
    Summable s0 ∧ Summable s1 ∧ Summable s2 ∧
      (((∑' n : ℕ, s0 n) - (∑' n : ℕ, s1 n)) - ((∑' n : ℕ, s2 n) / a)) = (((qPochInf (q) (q)) ^ 2) / (((qPochInf ((q ^ 3)) ((q ^ 3))) * (qPochInf ((-a)) (q))) * (qPochInf (((-q) / a)) (q)))) := by
  intro s0 s1 s2
  have hQ : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hs0 : Summable s0 :=
    entry1235_summable_first q (-a) (-(q ^ 3) / a) hQ hd0
  have hs1 : Summable s1 :=
    entry1235_summable_shift q ((-a) * q) (-(q ^ 2) / a) hQ hd1
  have hs2 : Summable s2 :=
    entry1235_summable_shift q ((-q) / a) ((-a) * q ^ 2) hQ hd2
  refine ⟨hs0, hs1, hs2, ?_⟩
  dsimp only [s0, s1, s2]
  by_cases hq0 : q = 0
  · subst q
    simp only [show (0 : ℂ) ^ 3 = 0 by norm_num,
      show (0 : ℂ) ^ 2 = 0 by norm_num, neg_zero, zero_mul, zero_div]
    have h0 := entry1235_first_at_zero
      (fun n => qPoch (-a) 0 (n + 1) * qPoch 0 0 n)
    have h12 := entry1235_shift_at_zero
      (fun n => qPoch 0 0 (n + 1) * qPoch 0 0 (n + 1))
    simp only [h0, h12, entry1235_inf_at_zero]
    simp [qPoch]
  · have hA : qPochInf (-a) q ≠ 0 := by
      intro h
      apply hd3
      rw [h, mul_zero, zero_mul]
    have hB : qPochInf ((-q) / a) q ≠ 0 := by
      intro h
      apply hd3
      rw [h, mul_zero]
    have horb : ∀ k : ℤ, a ≠ -(q ^ k) := by
      intro k hk
      cases k with
      | ofNat n =>
          change a = -(q ^ n) at hk
          cases n with
          | zero =>
              apply entry1235_inf_factor_ne_zero hq hA 0
              rw [hk]
              simp
          | succ n =>
              apply entry1235_inf_factor_ne_zero hq hB n
              rw [hk, pow_succ q n]
              have hn : q ^ n ≠ 0 := pow_ne_zero n hq0
              field_simp [hq0, hn] <;> ring
      | negSucc n =>
          rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega,
            zpow_neg, zpow_natCast] at hk
          apply entry1235_inf_factor_ne_zero hq hA (n + 1)
          rw [hk, neg_neg, inv_mul_cancel₀ (pow_ne_zero _ hq0), sub_self]
    have H := RNotes.PartI.Chapter12.Entry_12_3_5.entry_12_3_5 q a
      ⟨hq, hq0, ha, horb⟩
    have hm (x : ℂ) : 1 / a * x = x / a := by ring
    simpa only [RNotes.PartI.Chapter12.PF.poch, RNotes.PartI.Chapter12.PF.pinf,
      entry1235_qPoch_eq, entry1235_qPochInf_eq, neg_mul, neg_div, hm] using H
