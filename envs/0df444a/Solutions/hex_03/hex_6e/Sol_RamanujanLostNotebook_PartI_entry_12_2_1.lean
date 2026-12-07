-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_12_2_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T09:08:06.297544+00:00
-- url     : https://prove2.me/submissions/4c51e3fd-e6f0-4a2d-8603-dac105b31c09

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_7b.hex_03.Def_RNotes_PartI_Chapter12_Entry_12_2_1
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_12_2_1`

Title: Bilateral partial fractions for a quadratic q-series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.2.1, p. 264, eq. (12.2.6).
Follows from: `RNotes.PartI.Chapter12.Entry_12_2_1.entry_12_2_1 (q c) (h : Domain q c)`, display (12.2.6), with the rnote parameter `c` equal to the node's `a`; `Domain q c` is `‖q‖ < 1 ∧ q ≠ 0 ∧ c ≠ 0 ∧ ∀ k : ℤ, c ≠ -(q ^ (2 * k))`. Note: do not use the Statements.lean definition of the same name: it writes `p := qPochhammerFactor`, a single factor `1 - a * q ^ n`, where the book has a finite product, so it is not the identity the entry theorem proves.
Difference: the orbit condition of `Domain` is the node's `hd0` (`1 + a * q ^ (2 * n) ≠ 0` for all `n : ℤ`, with `k = -n`); `hd1` and `hd2` are extra.
Difference: the node adds `Summable` conjuncts for its series; the rnote theorem is only the `tsum` equation, so summability must be proved separately.
Difference: the node writes `(-(q ^ 2)) / a` where rnote writes `-(q ^ 2 / c)` (equal by `neg_div`).
Difference: rnote `poch` (`RNotes.PartI.Chapter12.PF.poch`) is the recursive `RNotes.Upstream.finiteQPoch`; platform `qPoch` is a `Finset.range` product; they are equal by `RNotes.finiteQPoch_eq_prod_range`.
Difference: rnote `pinf` is `qPochhammerInfinity`, the same product as platform `qPochInf` (name only).
-/
namespace RamanujanLostNotebook.PartI

open Filter
open scoped BigOperators Topology

private theorem entry1221_qPoch_eq_finite (a q : ℂ) (n : ℕ) :
    qPoch a q n = RNotes.Upstream.finiteQPoch a q n :=
  (RNotes.finiteQPoch_eq_prod_range a q n).symm

private theorem entry1221_inverse_bound {f : ℕ → ℂ} {x : ℂ}
    (hf : Tendsto f atTop (𝓝 x)) (hx : x ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖(f n)⁻¹‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto _ (hf.inv₀ hx)).exists_norm_le
  exact ⟨C, (norm_nonneg ((f 0)⁻¹)).trans (hC _ ⟨0, rfl⟩),
    fun n => hC _ ⟨n, rfl⟩⟩

private theorem entry1221_denominator_bounds (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : z ≠ 0) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      (∀ m : ℕ, ‖(1 - z * Q ^ m)⁻¹‖ ≤ C) ∧
      (∀ m : ℕ, ‖(Q ^ m - z)⁻¹‖ ≤ D) := by
  have ht : Tendsto (fun m : ℕ => Q ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ
  have h1 : Tendsto (fun m : ℕ => 1 - z * Q ^ m) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul ht))
  have h2 : Tendsto (fun m : ℕ => Q ^ m - z) atTop (𝓝 (-z)) := by
    simpa using ht.sub_const z
  obtain ⟨C, hC0, hC⟩ := entry1221_inverse_bound h1 (one_ne_zero : (1 : ℂ) ≠ 0)
  obtain ⟨D, hD0, hD⟩ := entry1221_inverse_bound h2 (neg_ne_zero.mpr hz)
  exact ⟨C, D, hC0, hD0, hC, hD⟩

private noncomputable def entry1221_positive (q z : ℂ) (m : ℕ) : ℂ :=
  q ^ (2 * m ^ 2 + m) / (1 - z * (q ^ 2) ^ m)

private noncomputable def entry1221_reflected (q z : ℂ) (m : ℕ) : ℂ :=
  q ^ (2 * m ^ 2 + m) / ((q ^ 2) ^ m - z)

private noncomputable def entry1221_bilateral (q z : ℂ) (n : ℤ) : ℂ :=
  q ^ (2 * n ^ 2 + n) / (1 - z * q ^ (2 * n))

private theorem entry1221_bilateral_pos (q z : ℂ) (m : ℕ) :
    entry1221_bilateral q z (m : ℤ) = entry1221_positive q z m := by
  unfold entry1221_bilateral entry1221_positive
  have hnum : 2 * (m : ℤ) ^ 2 + (m : ℤ) =
      ((2 * m ^ 2 + m : ℕ) : ℤ) := by norm_num
  have hden : 2 * (m : ℤ) = ((2 * m : ℕ) : ℤ) := by norm_num
  rw [hnum, hden, zpow_natCast, zpow_natCast]
  congr 3
  rw [← pow_mul]

private theorem entry1221_bilateral_neg (q z : ℂ) (hq0 : q ≠ 0) (m : ℕ) :
    entry1221_bilateral q z (-(m : ℤ)) = entry1221_reflected q z m := by
  unfold entry1221_bilateral entry1221_reflected
  rw [show (q ^ 2) ^ m = q ^ (2 * m) by rw [← pow_mul]]
  rw [show 2 * (-(m : ℤ)) ^ 2 + (-(m : ℤ)) =
      2 * (m : ℤ) ^ 2 - m by ring,
    show 2 * (-(m : ℤ)) = -(2 * (m : ℤ)) by ring,
    ← zpow_natCast q (2 * m ^ 2 + m),
    ← zpow_natCast q (2 * m), zpow_neg]
  have hcast : ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) := by norm_num
  rw [hcast]
  have hx : q ^ (2 * (m : ℤ)) ≠ 0 := zpow_ne_zero _ hq0
  rw [show 1 - z * (q ^ (2 * (m : ℤ)))⁻¹ =
      (q ^ (2 * (m : ℤ)) - z) / q ^ (2 * (m : ℤ)) by
        field_simp [hx]]
  rw [div_div_eq_mul_div, ← zpow_add₀ hq0]
  congr 1
  norm_num
  ring_nf

private theorem entry1221_bilateral_summable (q z : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (hz : z ≠ 0) :
    Summable (entry1221_bilateral q z) := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  obtain ⟨C, D, hC0, hD0, hC, hD⟩ := entry1221_denominator_bounds (q ^ 2) z hQ hz
  have hg := summable_geometric_of_lt_one (norm_nonneg q) hq
  have hpos : Summable (entry1221_positive q z) := by
    apply (hg.mul_left C).of_norm_bounded
    intro m
    rw [entry1221_positive, div_eq_mul_inv, norm_mul, norm_pow]
    calc
      _ ≤ ‖q‖ ^ m * C := mul_le_mul
        (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)) (hC m)
        (norm_nonneg _) (by positivity)
      _ = _ := mul_comm _ _
  have hneg : Summable (entry1221_reflected q z) := by
    apply (hg.mul_left D).of_norm_bounded
    intro m
    rw [entry1221_reflected, div_eq_mul_inv, norm_mul, norm_pow]
    calc
      _ ≤ ‖q‖ ^ m * D := mul_le_mul
        (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)) (hD m)
        (norm_nonneg _) (by positivity)
      _ = _ := mul_comm _ _
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · exact hpos.congr fun m => (entry1221_bilateral_pos q z m).symm
  · exact hneg.congr fun m => (entry1221_bilateral_neg q z hq0 m).symm

private theorem entry1221_unilateral_summable (q a : ℂ) (hq : ‖q‖ < 1)
    (hd : ∀ n : ℕ,
      qPoch (-a) (q ^ 2) (n + 1) *
        qPoch ((-(q ^ 2)) / a) (q ^ 2) n ≠ 0) :
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch q (q ^ 2) n *
      q ^ (n ^ 2) / (qPoch (-a) (q ^ 2) (n + 1) *
        qPoch ((-(q ^ 2)) / a) (q ^ 2) n)) := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  simp only [entry1221_qPoch_eq_finite] at hd
  have hAne (n : ℕ) : RNotes.Upstream.finiteQPoch (-a) (q ^ 2) n ≠ 0 := by
    cases n with
    | zero => simp
    | succ n =>
      intro hz
      exact hd n (by rw [hz, zero_mul])
  have hBne (n : ℕ) :
      RNotes.Upstream.finiteQPoch ((-(q ^ 2)) / a) (q ^ 2) n ≠ 0 := by
    intro hz
    exact hd n (by rw [hz, mul_zero])
  obtain ⟨C, hC⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound q (q ^ 2) hQ
  obtain ⟨A, hA⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-a) (q ^ 2) hQ
      (RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (-a) (q ^ 2) hQ hAne)
  obtain ⟨B, hB⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      ((-(q ^ 2)) / a) (q ^ 2) hQ
      (RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch
        ((-(q ^ 2)) / a) (q ^ 2) hQ hBne)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hmajor : Summable (fun n : ℕ => (C * (A * B)) * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (C * (A * B))
  apply hmajor.of_norm_bounded
  intro n
  have hp : ‖q‖ ^ (n ^ 2) ≤ ‖q‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le
      (by simpa only [pow_two] using Nat.le_mul_self n)
  have hab :
      ‖(RNotes.Upstream.finiteQPoch (-a) (q ^ 2) (n + 1))⁻¹‖ *
        ‖(RNotes.Upstream.finiteQPoch ((-(q ^ 2)) / a) (q ^ 2) n)⁻¹‖ ≤ A * B :=
    mul_le_mul (hA (n + 1)) (hB n) (norm_nonneg _) hA0
  simp only [entry1221_qPoch_eq_finite, div_eq_mul_inv, mul_inv,
    norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc
    _ ≤ (C * ‖q‖ ^ n) * (A * B) := by
      exact mul_le_mul
        (mul_le_mul (hC n) hp (pow_nonneg (norm_nonneg q) _) hC0)
        hab (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg hC0 (pow_nonneg (norm_nonneg q) n))
    _ = (C * (A * B)) * ‖q‖ ^ n := by ring

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open scoped BigOperators Topology
theorem solution (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (a : ℂ) (ha : a ≠ 0)
    (hd0 : ∀ n : ℤ, (1 + (a * (q ^ (2 * n)))) ≠ 0)
    (hd1 : ∀ n : ℕ, ((qPoch ((-a)) ((q ^ 2)) ((n + 1))) * (qPoch (((-(q ^ 2)) / a)) ((q ^ 2)) (n))) ≠ 0)
    (hd2 : (qPochInf ((q ^ 2)) ((q ^ 2))) ≠ 0) :
    let s0 : ℤ → ℂ := fun n => ((q ^ ((2 * (n ^ 2)) + n)) / (1 + (a * (q ^ (2 * n)))))
    let s1 : ℕ → ℂ := fun n => (((((-1 : ℂ) ^ n) * (qPoch (q) ((q ^ 2)) (n))) * (q ^ (n ^ 2))) / ((qPoch ((-a)) ((q ^ 2)) ((n + 1))) * (qPoch (((-(q ^ 2)) / a)) ((q ^ 2)) (n))))
    Summable s0 ∧ Summable s1 ∧
      (((qPochInf (q) ((q ^ 2))) / (qPochInf ((q ^ 2)) ((q ^ 2)))) * (∑' n : ℤ, s0 n)) = (∑' n : ℕ, s1 n) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · refine (entry1221_bilateral_summable q (-a) hq hq0 (neg_ne_zero.mpr ha)).congr ?_
    intro n
    simp only [entry1221_bilateral, neg_mul, sub_neg_eq_add]
  · exact entry1221_unilateral_summable q a hq hd1
  · have hdom : RNotes.PartI.Chapter12.Entry_12_2_1.Domain q a := by
      refine ⟨hq, hq0, ha, ?_⟩
      intro k hk
      apply hd0 (-k)
      have hp : q ^ (2 * k) * q ^ (2 * (-k)) = 1 := by
        rw [← zpow_add₀ hq0, show 2 * k + 2 * (-k) = 0 by ring, zpow_zero]
      rw [hk, neg_mul, hp, add_neg_cancel]
    have he := RNotes.PartI.Chapter12.Entry_12_2_1.entry_12_2_1 q a hdom
    have harg : (-(q ^ 2)) / a = -(q ^ 2 / a) := by ring
    simp only [entry1221_qPoch_eq_finite, harg]
    exact he
