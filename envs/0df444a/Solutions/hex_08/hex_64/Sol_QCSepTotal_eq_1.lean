-- Prove2me | solution 1 for QCSepTotal.eq_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:06:59.385887+00:00
-- url     : https://prove2.me/submissions/ddff313c-ced9-427a-8b42-fcafa4f50a1b

import Definitions.hex_39.hex_71.Def_QCSepTotal_tv
import Definitions.hex_95.hex_b3.Def_QCSepTotal_hellingerSq

set_option autoImplicit false
open scoped BigOperators
open QCSepTotal

private lemma pointwise_sqdiff_le (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (Real.sqrt p - Real.sqrt q)^2 ≤ |p-q| := by
  have ha := Real.sq_sqrt hp
  have hb := Real.sq_sqrt hq
  rcases le_total p q with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have hs := Real.sqrt_le_sqrt h
    have hm := mul_nonneg (Real.sqrt_nonneg p) (sub_nonneg.mpr hs)
    nlinarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have hs := Real.sqrt_le_sqrt h
    have hm := mul_nonneg (Real.sqrt_nonneg q) (sub_nonneg.mpr hs)
    nlinarith

private lemma pointwise_abs_factor (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    |p-q| = |Real.sqrt p - Real.sqrt q| * (Real.sqrt p + Real.sqrt q) := by
  have h : p-q = (Real.sqrt p - Real.sqrt q) * (Real.sqrt p + Real.sqrt q) := by
    nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq]
  rw [h, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg p) (Real.sqrt_nonneg q))]

theorem solution {α : Type*} (P Q : PMF α) :
    hellingerSq P Q ≤ tv P Q ∧ tv P Q ≤ Real.sqrt 2 * Real.sqrt (hellingerSq P Q) := by
  let p : α → ℝ := fun z => (P z).toReal
  let q : α → ℝ := fun z => (Q z).toReal
  let r : α → ℝ := fun z => Real.sqrt (p z) * Real.sqrt (q z)
  have hp0 : ∀ z, 0 ≤ p z := fun z => ENNReal.toReal_nonneg
  have hq0 : ∀ z, 0 ≤ q z := fun z => ENNReal.toReal_nonneg
  have hp : Summable p := ENNReal.summable_toReal P.tsum_coe_ne_top
  have hq : Summable q := ENNReal.summable_toReal Q.tsum_coe_ne_top
  have hpsum : ∑' z, p z = 1 := by
    simpa only [p, P.tsum_coe, ENNReal.toReal_one] using
      (ENNReal.tsum_toReal_eq P.apply_ne_top).symm
  have hqsum : ∑' z, q z = 1 := by
    simpa only [q, Q.tsum_coe, ENNReal.toReal_one] using
      (ENNReal.tsum_toReal_eq Q.apply_ne_top).symm
  have hr0 : ∀ z, 0 ≤ r z := fun z =>
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hrle : ∀ z, r z ≤ (p z + q z) / 2 := by
    intro z
    dsimp [r]
    nlinarith [sq_nonneg (Real.sqrt (p z) - Real.sqrt (q z)),
      Real.sq_sqrt (hp0 z), Real.sq_sqrt (hq0 z)]
  have hr : Summable r := Summable.of_nonneg_of_le hr0 hrle ((hp.add hq).div_const 2)
  have hrsum : ∑' z, r z ≤ 1 := by
    have H := hr.tsum_le_tsum hrle ((hp.add hq).div_const 2)
    simpa [tsum_div_const, hp.tsum_add hq, hpsum, hqsum] using H
  have hdef : hellingerSq P Q = 1 - ∑' z, r z := by
    unfold hellingerSq
    congr 1
    apply tsum_congr
    intro z
    exact Real.sqrt_mul (hp0 z) (q z)
  have hh0 : 0 ≤ hellingerSq P Q := by rw [hdef]; linarith
  let a : α → ℝ := fun z => (Real.sqrt (p z) - Real.sqrt (q z))^2
  let b : α → ℝ := fun z => (Real.sqrt (p z) + Real.sqrt (q z))^2
  have hae : ∀ z, a z = p z + q z - 2 * r z := by
    intro z
    dsimp [a, r]
    nlinarith [Real.sq_sqrt (hp0 z), Real.sq_sqrt (hq0 z)]
  have hbe : ∀ z, b z = p z + q z + 2 * r z := by
    intro z
    dsimp [b, r]
    nlinarith [Real.sq_sqrt (hp0 z), Real.sq_sqrt (hq0 z)]
  have ha : Summable a := ((hp.add hq).sub (hr.mul_left 2)).congr (fun z => (hae z).symm)
  have hb : Summable b := ((hp.add hq).add (hr.mul_left 2)).congr (fun z => (hbe z).symm)
  have hasum : ∑' z, a z = 2 * hellingerSq P Q := by
    simp_rw [hae]
    rw [(hp.add hq).tsum_sub (hr.mul_left 2), hp.tsum_add hq, tsum_mul_left,
      hpsum, hqsum, hdef]
    ring
  have hbsum : ∑' z, b z ≤ 4 := by
    simp_rw [hbe]
    rw [(hp.add hq).tsum_add (hr.mul_left 2), hp.tsum_add hq, tsum_mul_left, hpsum, hqsum]
    linarith
  have htv : Summable (fun z => |p z - q z|) := summable_abs_iff.mpr (hp.sub hq)
  constructor
  · have H := ha.tsum_le_tsum (fun z => pointwise_sqdiff_le (p z) (q z) (hp0 z) (hq0 z)) htv
    rw [hasum] at H
    change hellingerSq P Q ≤ (∑' z, |p z-q z|)/2
    linarith
  · have H : (∑' z, |p z-q z|) ≤ 2 * (Real.sqrt 2 * Real.sqrt (hellingerSq P Q)) := by
      apply htv.tsum_le_of_sum_le
      intro s
      have hsa : ∑ z ∈ s, a z ≤ 2 * hellingerSq P Q := by
        rw [← hasum]
        exact ha.sum_le_tsum s (fun z _ => sq_nonneg _)
      have hsb : ∑ z ∈ s, b z ≤ 4 :=
        (hb.sum_le_tsum s (fun z _ => sq_nonneg _)).trans hbsum
      calc
        ∑ z ∈ s, |p z - q z| =
            ∑ z ∈ s, |Real.sqrt (p z) - Real.sqrt (q z)| *
                (Real.sqrt (p z) + Real.sqrt (q z)) :=
          Finset.sum_congr rfl (fun z _ => pointwise_abs_factor (p z) (q z) (hp0 z) (hq0 z))
        _ ≤ Real.sqrt (∑ z ∈ s, a z) * Real.sqrt (∑ z ∈ s, b z) := by
          simpa only [a, b, sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt s
            (fun z => |Real.sqrt (p z) - Real.sqrt (q z)|)
            (fun z => Real.sqrt (p z) + Real.sqrt (q z))
        _ ≤ Real.sqrt (2 * hellingerSq P Q) * Real.sqrt 4 :=
          mul_le_mul (Real.sqrt_le_sqrt hsa) (Real.sqrt_le_sqrt hsb)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = 2 * (Real.sqrt 2 * Real.sqrt (hellingerSq P Q)) := by
          rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
          norm_num
          ring
    change (∑' z, |p z-q z|)/2 ≤ Real.sqrt 2 * Real.sqrt (hellingerSq P Q)
    linarith
