-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_dafermos_affine
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:24:40.3036+00:00
-- url     : https://prove2.me/submissions/3d19c382-cb09-4421-8a24-55bd6531ba47

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_29.hex_ed.Thm_CarbonPricingTraffic_lemma_3_1

open CarbonPricingTraffic in
theorem solution (N : Inst) (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ)
    (hsym : ∀ p q, A p q = A q p) (hpsd : ∀ v : N.Flow, 0 ≤ ∑ p, ∑ q, v p * A p q * v q) :
    let c : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    let Φ : N.Flow → ℝ := fun x => (1 / 2) * ∑ p, ∑ q, x p * A p q * x q + ∑ p, b p * x p
    ConvexOn ℝ Set.univ Φ ∧
    (∀ x y : N.Flow, Φ y = Φ x + ∑ p, c x p * (y p - x p) +
      (1 / 2) * ∑ p, ∑ q, (y p - x p) * A p q * (y q - x q)) ∧
    (∀ x ∈ N.feasible, N.IsWardrop c x ↔ ∀ y ∈ N.feasible, Φ x ≤ Φ y) := by
  intro c Φ
  -- (C) the value of `Φ` on a convex combination
  have hC : ∀ (x y : N.Flow) (t : ℝ), Φ ((1 - t) • x + t • y) = (1 - t) * Φ x + t * Φ y -
      (1 - t) * t / 2 * ∑ p, ∑ q, (y p - x p) * A p q * (y q - x q) := by
    intro x y t
    show (1 / 2) * ∑ p, ∑ q, ((1 - t) • x + t • y) p * A p q * ((1 - t) • x + t • y) q +
        ∑ p, b p * ((1 - t) • x + t • y) p =
      (1 - t) * ((1 / 2) * ∑ p, ∑ q, x p * A p q * x q + ∑ p, b p * x p) +
        t * ((1 / 2) * ∑ p, ∑ q, y p * A p q * y q + ∑ p, b p * y p) -
        (1 - t) * t / 2 * ∑ p, ∑ q, (y p - x p) * A p q * (y q - x q)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have e1 : ∑ p, ∑ q, ((1 - t) * x p + t * y p) * A p q * ((1 - t) * x q + t * y q) =
        ∑ p, ∑ q, ((1 - t) * (x p * A p q * x q) + t * (y p * A p q * y q) -
          (1 - t) * t * ((y p - x p) * A p q * (y q - x q))) :=
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    have e2 : ∑ p, b p * ((1 - t) * x p + t * y p) =
        ∑ p, ((1 - t) * (b p * x p) + t * (b p * y p)) :=
      Finset.sum_congr rfl fun p _ => by ring
    rw [e1, e2]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  -- (D) the exact second-order expansion (uses symmetry)
  have hD : ∀ x y : N.Flow, Φ y = Φ x + ∑ p, c x p * (y p - x p) +
      (1 / 2) * ∑ p, ∑ q, (y p - x p) * A p q * (y q - x q) := by
    intro x y
    show (1 / 2) * ∑ p, ∑ q, y p * A p q * y q + ∑ p, b p * y p =
      ((1 / 2) * ∑ p, ∑ q, x p * A p q * x q + ∑ p, b p * x p) +
        ∑ p, (∑ q, A p q * x q + b p) * (y p - x p) +
        (1 / 2) * ∑ p, ∑ q, (y p - x p) * A p q * (y q - x q)
    have e1 : ∑ p, ∑ q, y p * A p q * y q = ∑ p, ∑ q, (x p * A p q * x q +
        x p * A p q * (y q - x q) + (y p - x p) * A p q * x q +
        (y p - x p) * A p q * (y q - x q)) :=
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    have cross : ∑ p, ∑ q, x p * A p q * (y q - x q) = ∑ p, ∑ q, (y p - x p) * A p q * x q := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [hsym q p]; ring
    have e2 : ∑ p, (∑ q, A p q * x q + b p) * (y p - x p) =
        ∑ p, ∑ q, (y p - x p) * A p q * x q + ∑ p, b p * (y p - x p) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [add_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun q _ => by ring
    have e3 : ∑ p, b p * y p = ∑ p, b p * x p + ∑ p, b p * (y p - x p) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [e1, e2, e3]
    simp only [Finset.sum_add_distrib]
    rw [cross]
    ring
  refine ⟨⟨convex_univ, fun x _ y _ a b' ha hb hab => ?_⟩, hD, fun x hx => ?_⟩
  · have ha' : a = 1 - b' := by linarith
    subst ha'
    simp only [smul_eq_mul]
    rw [hC x y b']
    have := mul_nonneg (mul_nonneg ha hb) (hpsd (fun p => y p - x p))
    linarith
  · rw [CarbonPricingTraffic.lemma_3_1 N c x hx]
    constructor
    · intro hvi y hy
      rw [hD x y]
      have h1 := hvi y hy
      have h2 := hpsd (fun p => y p - x p)
      linarith
    · intro hmin y hy
      by_contra hneg
      push_neg at hneg
      set s := ∑ p, c x p * (y p - x p) with hs
      set Q0 := ∑ p, ∑ q, (y p - x p) * A p q * (y q - x q) with hQ0
      have hQ : 0 ≤ Q0 := hpsd (fun p => y p - x p)
      have hden : 0 < Q0 - s := by linarith
      set t := -s / (Q0 - s) with ht
      have ht0 : 0 < t := div_pos (by linarith) hden
      have htQ : t * (Q0 - s) = -s := by rw [ht]; field_simp
      have ht1 : t ≤ 1 := by
        rw [ht, div_le_one hden]; linarith
      have hz : (1 - t) • x + t • y ∈ N.feasible := by
        refine ⟨fun ip => ?_, fun i => ?_⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have := hx.1 ip
          have := hy.1 ip
          have : 0 ≤ 1 - t := by linarith
          positivity
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2 i, hy.2 i]
          ring
      have h1 := hmin _ hz
      rw [hC x y t, hD x y] at h1
      have hts : t * s < 0 := mul_neg_of_pos_of_neg ht0 hneg
      have hts2 : t * (t * s) < 0 := mul_neg_of_pos_of_neg ht0 hts
      have key : (1 - t) * Φ x + t * (Φ x + s + 1 / 2 * Q0) - (1 - t) * t / 2 * Q0 =
          Φ x + (t * s + t * (t * s)) / 2 := by
        linear_combination (t / 2) * htQ
      linarith
