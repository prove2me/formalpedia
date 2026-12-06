-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_12_3_9
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T20:23:18.445181+00:00
-- url     : https://prove2.me/submissions/20ae654c-6fbb-4e1f-8aac-a7aaac5027db

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_ed.hex_1b.Def_RNotes_PartI_Chapter12_Entry_12_3_9
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_12_3_9`

Title: Odd-pole expansion with a theta denominator.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.3.9, p. 272, eq. (12.3.20).
Follows from: `RNotes.PartI.Chapter12.Entry_12_3_9.entry_12_3_9 (q a) (h : Domain q a)`, display (12.3.20); `Domain q a` is `‖q‖ < 1 ∧ q ≠ 0 ∧ a ≠ 0 ∧ ∀ k : ℤ, a ≠ q ^ (2 * k + 1)`. Note: do not use the Statements.lean definition of the same name: it writes `p := qPochhammerFactor`, a single factor `1 - a * q ^ n`, where the book has a finite product, so it is not the identity the entry theorem proves.
Difference: missing hypothesis: rnote `Domain` requires `q ≠ 0` and the node does not assume it, so the case `q = 0` must be handled directly; the remaining parts of `Domain` (`a ≠ q ^ (2 * k + 1)` for all `k : ℤ`, from `hd0`) follow from the node's nonvanishing hypotheses.
Difference: the node adds `Summable` conjuncts for its series; the rnote theorem is only the `tsum` equation, so summability must be proved separately.
Difference: rnote writes the right side as `1 / ramPhi (-q) * ∑' ...`, the node as `(∑' ...) / thetaPhi (-q)`.
Difference: rnote `poch` (`RNotes.PartI.Chapter12.PF.poch`) is the recursive `RNotes.Upstream.finiteQPoch`; platform `qPoch` is a `Finset.range` product; they are equal by `RNotes.finiteQPoch_eq_prod_range`.
Difference: rnote `ramPhi`/`ramPsi` (namespace `RNotes.PartI.Chapter12.PF`) have the same formulas as platform `thetaPhi`/`thetaPsi` (name only).
-/
namespace RamanujanLostNotebook.PartI

open Filter
open scoped Topology

private theorem entry1239_poch (x Q : ℂ) (n : ℕ) :
    qPoch x Q n = RNotes.Upstream.finiteQPoch x Q n :=
  (RNotes.finiteQPoch_eq_prod_range x Q n).symm

private theorem entry1239_phi (q : ℂ) :
    RNotes.PartI.Chapter12.PF.ramPhi q = thetaPhi q := rfl

private theorem entry1239_prefix_ne_zero {x Q : ℂ}
    (h : ∀ n : ℕ, qPoch x Q (n + 1) ≠ 0) :
    ∀ n : ℕ, RNotes.Upstream.finiteQPoch x Q n ≠ 0 := by
  intro n
  cases n with
  | zero => simp [RNotes.Upstream.finiteQPoch_zero]
  | succ n =>
      simpa only [entry1239_poch, Nat.succ_eq_add_one] using h n

private theorem entry1239_left_summable (q a : ℂ) (hq : ‖q‖ < 1)
    (hd : ∀ n : ℕ, qPoch (a * q) (q ^ 2) (n + 1) *
      qPoch (q / a) (q ^ 2) (n + 1) ≠ 0) :
    Summable (fun n : ℕ => qPoch (-q) q (2 * n) * q ^ (n + 1) /
      (qPoch (a * q) (q ^ 2) (n + 1) *
        qPoch (q / a) (q ^ 2) (n + 1))) := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hA : ∀ n : ℕ, RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) n ≠ 0 :=
    entry1239_prefix_ne_zero (fun n h => hd n (by rw [h, zero_mul]))
  have hB : ∀ n : ℕ, RNotes.Upstream.finiteQPoch (q / a) (q ^ 2) n ≠ 0 :=
    entry1239_prefix_ne_zero (fun n h => hd n (by rw [h, mul_zero]))
  have hAi := RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch
    (a * q) (q ^ 2) hQ hA
  have hBi := RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch
    (q / a) (q ^ 2) hQ hB
  have hshift : Tendsto (fun n : ℕ => n + 1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    exact eventually_atTop.2 ⟨b, fun n hn => by omega⟩
  have hdouble : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    exact eventually_atTop.2 ⟨b, fun n hn => by omega⟩
  have hN : Tendsto (fun n : ℕ => RNotes.Upstream.finiteQPoch (-q) q (2 * n))
      atTop (𝓝 (RNotes.qPochhammerInfinity (-q) q)) :=
    (RNotes.tendsto_finiteQPoch_atTop (-q) q hq).comp hdouble
  have hAt : Tendsto
      (fun n : ℕ => RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) (n + 1))
      atTop (𝓝 (RNotes.qPochhammerInfinity (a * q) (q ^ 2))) :=
    (RNotes.tendsto_finiteQPoch_atTop (a * q) (q ^ 2) hQ).comp hshift
  have hBt : Tendsto
      (fun n : ℕ => RNotes.Upstream.finiteQPoch (q / a) (q ^ 2) (n + 1))
      atTop (𝓝 (RNotes.qPochhammerInfinity (q / a) (q ^ 2))) :=
    (RNotes.tendsto_finiteQPoch_atTop (q / a) (q ^ 2) hQ).comp hshift
  have hcoef : Tendsto
      (fun n : ℕ => RNotes.Upstream.finiteQPoch (-q) q (2 * n) /
        (RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) (n + 1) *
          RNotes.Upstream.finiteQPoch (q / a) (q ^ 2) (n + 1)))
      atTop (𝓝 (RNotes.qPochhammerInfinity (-q) q /
        (RNotes.qPochhammerInfinity (a * q) (q ^ 2) *
          RNotes.qPochhammerInfinity (q / a) (q ^ 2)))) :=
    hN.div (hAt.mul hBt) (mul_ne_zero hAi hBi)
  have hs : Summable (fun n : ℕ => q ^ (n + 1) *
      (RNotes.Upstream.finiteQPoch (-q) q (2 * n) /
        (RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) (n + 1) *
          RNotes.Upstream.finiteQPoch (q / a) (q ^ 2) (n + 1)))) :=
    RNotes.PartI.Chapter12.PF.summable_pow_mul_of_tendsto
      hq (k := fun n => n + 1) (fun n => Nat.le_succ n) hcoef
  refine hs.congr ?_
  intro n
  simp only [entry1239_poch, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

private theorem entry1239_right_summable (q a : ℂ) (hq : ‖q‖ < 1)
    (ha : a ≠ 0) :
    Summable (fun n : ℕ => (-1 : ℂ) ^ n *
      (q ^ ((n + 1) ^ 2) / (1 - a * q ^ (2 * n + 1)) +
        q ^ ((n + 1) ^ 2) / (a - q ^ (2 * n + 1)))) := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hx : Tendsto (fun n : ℕ => q ^ (2 * n + 1)) atTop (𝓝 (0 : ℂ)) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ).const_mul q
    simpa only [mul_zero, pow_succ', pow_mul] using ht
  have h1 : Tendsto (fun n : ℕ => 1 - a * q ^ (2 * n + 1))
      atTop (𝓝 (1 : ℂ)) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hx.const_mul a)
  have h2 : Tendsto (fun n : ℕ => a - q ^ (2 * n + 1)) atTop (𝓝 a) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hx
  have hcoef := (h1.inv₀ (one_ne_zero : (1 : ℂ) ≠ 0)).add (h2.inv₀ ha)
  have hs := RNotes.PartI.Chapter12.PF.summable_pow_mul_of_tendsto
    hq (k := fun n => (n + 1) ^ 2) (by intro n; nlinarith) hcoef
  refine hs.norm.of_norm_bounded ?_
  intro n
  have he :
      (-1 : ℂ) ^ n *
          (q ^ ((n + 1) ^ 2) / (1 - a * q ^ (2 * n + 1)) +
            q ^ ((n + 1) ^ 2) / (a - q ^ (2 * n + 1))) =
        (-1 : ℂ) ^ n * (q ^ ((n + 1) ^ 2) *
          ((1 - a * q ^ (2 * n + 1))⁻¹ + (a - q ^ (2 * n + 1))⁻¹)) := by
    simp only [div_eq_mul_inv]
    ring
  rw [he, norm_mul]
  simp

private theorem entry1239_odd_orbit (q a : ℂ) (hq0 : q ≠ 0)
    (hd : ∀ n : ℕ, (1 - a * q ^ (2 * n + 1)) *
      (a - q ^ (2 * n + 1)) ≠ 0) :
    ∀ k : ℤ, a ≠ q ^ (2 * k + 1) := by
  intro k hk
  cases k with
  | ofNat n =>
      have he : 2 * (Int.ofNat n) + 1 = ((2 * n + 1 : ℕ) : ℤ) := by
        change 2 * (n : ℤ) + 1 = ((2 * n + 1 : ℕ) : ℤ)
        push_cast
        ring
      rw [he, zpow_natCast] at hk
      apply hd n
      rw [hk, sub_self, mul_zero]
  | negSucc n =>
      have he : 2 * (Int.negSucc n) + 1 = -((2 * n + 1 : ℕ) : ℤ) := by
        change 2 * (-((n : ℤ) + 1)) + 1 = -((2 * n + 1 : ℕ) : ℤ)
        push_cast
        ring
      rw [he, zpow_neg, zpow_natCast] at hk
      apply hd n
      rw [hk, inv_mul_cancel₀ (pow_ne_zero (2 * n + 1) hq0), sub_self, zero_mul]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open scoped Topology
theorem solution (q : ℂ) (hq : ‖q‖ < 1) (a : ℂ) (ha : a ≠ 0)
    (hd0 : ∀ n : ℕ, ((qPoch ((a * q)) ((q ^ 2)) ((n + 1))) * (qPoch ((q / a)) ((q ^ 2)) ((n + 1)))) ≠ 0)
    (hd1 : ∀ n : ℕ, ((1 - (a * (q ^ ((2 * n) + 1)))) * (a - (q ^ ((2 * n) + 1)))) ≠ 0)
    (hd2 : (thetaPhi ((-q))) ≠ 0) :
    let s0 : ℕ → ℂ := fun n => (((qPoch ((-q)) (q) ((2 * n))) * (q ^ (n + 1))) / ((qPoch ((a * q)) ((q ^ 2)) ((n + 1))) * (qPoch ((q / a)) ((q ^ 2)) ((n + 1)))))
    let s1 : ℕ → ℂ := fun n => (((-1 : ℂ) ^ n) * (((q ^ ((n + 1) ^ 2)) / (1 - (a * (q ^ ((2 * n) + 1))))) + ((q ^ ((n + 1) ^ 2)) / (a - (q ^ ((2 * n) + 1))))))
    Summable s0 ∧ Summable s1 ∧
      ((1 + (1 / a)) * (∑' n : ℕ, s0 n)) = ((∑' n : ℕ, s1 n) / (thetaPhi ((-q)))) := by
  intro s0 s1
  have hs0 : Summable s0 := entry1239_left_summable q a hq hd0
  have hs1 : Summable s1 := entry1239_right_summable q a hq ha
  refine ⟨hs0, hs1, ?_⟩
  by_cases hq0 : q = 0
  · have hz0 : ∀ n : ℕ, s0 n = 0 := by
      intro n
      simp only [s0, hq0, zero_pow (Nat.succ_ne_zero n), mul_zero, zero_div]
    have hz1 : ∀ n : ℕ, s1 n = 0 := by
      intro n
      have hn : (n + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.succ_ne_zero n)
      simp only [s1, hq0, zero_pow hn, zero_div, add_zero, mul_zero]
    simp only [hz0, hz1, tsum_zero, mul_zero, zero_div]
  · have H := RNotes.PartI.Chapter12.Entry_12_3_9.entry_12_3_9 q a
      ⟨hq, hq0, ha, entry1239_odd_orbit q a hq0 hd1⟩
    have hm (x y : ℂ) : 1 / x * y = y / x := by ring
    simpa only [s0, s1, RNotes.PartI.Chapter12.PF.poch,
      entry1239_poch, entry1239_phi, hm] using H
