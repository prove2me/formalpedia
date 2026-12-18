-- Prove2me | solution 1 for UFThreshold.lemma_7
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:15:40.091145+00:00
-- url     : https://prove2.me/submissions/9b0c1817-59d7-4c08-a3d3-e78a002fc88e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_7e.hex_4b.Def_UFThreshold_EdgeClustering
import Theorems.hex_1c.hex_1a.Thm_UFThreshold_lemma_6

open MeasureTheory

universe u

open UFThreshold

namespace L7Work

/-- `∑_{j<k} 2^j = 2^k - 1`. -/
lemma geom_two (k : ℕ) : ∑ j ∈ Finset.range k, 2 ^ j = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- The level-`i` factor bound `b_i + d_i/2 ≤ A λ^{f(i+1)}`. -/
lemma factor_le (β γ lam : ℝ) (hγ : 0 ≤ γ) (hlam : 1 < lam) (f : ℕ → ℝ) (hfm : Monotone f)
    (i : ℕ) :
    (β * lam ^ f (i + 1) + 1) + (γ * lam ^ f i - 1) / 2 ≤
      (β + (γ + lam ^ (-f 1)) / 2) * lam ^ f (i + 1) := by
  have hlam0 : 0 < lam := by linarith
  have h1 : lam ^ f i ≤ lam ^ f (i + 1) :=
    Real.rpow_le_rpow_of_exponent_le hlam.le (hfm (Nat.le_succ i))
  have h2 : 1 ≤ lam ^ (-f 1) * lam ^ f (i + 1) := by
    rw [← Real.rpow_add hlam0]
    apply Real.one_le_rpow hlam.le
    have : f 1 ≤ f (i + 1) := hfm (by omega)
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hγ, h2]

end L7Work

theorem solution (Λ Δ : ℝ) (hΛ : 0 < Λ) (hΔ : 0 < Δ) (ξ : ℝ) (hξ : 1 ≤ ξ)
    (β γ lam : ℝ) (hβ : 0 < β) (hγ : 0 < γ) (hlam : 1 < lam)
    (f : ℕ → ℝ) (hf0 : ∀ k, 0 ≤ f k) (hfm : Monotone f) (c M : ℝ) (hc : 0 < c)
    (hsum : ∀ k : ℕ, ∑ j ∈ Finset.range k, f (k - j) * (2 : ℝ) ^ j ≤ c * 2 ^ k + M)
    (hdb : ∀ k : ℕ, 0 < γ * lam ^ f k - 1 ∧ γ * lam ^ f k - 1 ≤ β * lam ^ f (k + 1) + 1)
    (hscale : ∀ k : ℕ,
      4 * (γ * lam ^ f k - 1) + 3 * (β * lam ^ f (k + 1) + 1) ≤ γ * lam ^ f (k + 1) - 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type u) (G : SimpleGraph V), LocalityBound G Λ Δ →
      ∀ (p pt : ℝ), 0 ≤ p → 0 ≤ pt → pt ≤ ξ * p →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (N : Ω → Set G.edgeSet), HasEdgeRate G μ N pt →
      ∀ (k : ℕ) (e : G.edgeSet),
        μ {ω | e ∈ unclustered G (fun k => γ * lam ^ f k - 1) (fun k => β * lam ^ f (k + 1) + 1)
            (N ω) k} ≤
          ENNReal.ofReal (C * (p / (1 / (ξ * Λ * lam ^ (c * Δ) *
            (β + (γ + lam ^ (-f 1)) / 2) ^ Δ))) ^ (2 ^ k)) := by
  set A : ℝ := β + (γ + lam ^ (-f 1)) / 2 with hA
  have hlam0 : 0 < lam := by linarith
  have hA0 : 0 < A := by
    have : 0 < lam ^ (-f 1) := Real.rpow_pos_of_pos hlam0 _
    rw [hA]; positivity
  have hAD : 0 < A ^ Δ := Real.rpow_pos_of_pos hA0 _
  have hΛA : 0 < Λ * A ^ Δ := mul_pos hΛ hAD
  refine ⟨lam ^ (Δ * M) / (Λ * A ^ Δ), by positivity, ?_⟩
  intro V G hloc p pt hp hpt hptp Ω _ μ _ N hN k e
  have hseq : ScaleSeq (fun k => γ * lam ^ f k - 1) (fun k => β * lam ^ f (k + 1) + 1) := by
    refine ⟨?_, ?_, fun k => hdb k⟩
    · intro i j hij
      have : lam ^ f i ≤ lam ^ f j := Real.rpow_le_rpow_of_exponent_le hlam.le (hfm hij)
      simp only
      nlinarith
    · intro i j hij
      have : lam ^ f (i + 1) ≤ lam ^ f (j + 1) :=
        Real.rpow_le_rpow_of_exponent_le hlam.le (hfm (by omega))
      simp only
      nlinarith
  have h6 := UFThreshold.lemma_6 G Λ Δ hΛ hΔ hloc _ _ hseq hscale μ N pt hpt hN k e
  refine le_trans h6 (ENNReal.ofReal_le_ofReal ?_)
  -- bound on the cluster product
  have hfac : ∀ j ∈ Finset.range k,
      (Λ * ((fun k => β * lam ^ f (k + 1) + 1) (k - j - 1) +
          (fun k => γ * lam ^ f k - 1) (k - j - 1) / 2) ^ Δ) ^ (2 ^ j) ≤
        (Λ * A ^ Δ) ^ (2 ^ j) * lam ^ (Δ * (f (k - j) * (2 : ℝ) ^ j)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hk : k - j - 1 + 1 = k - j := by omega
    have hpos : 0 < (β * lam ^ f (k - j - 1 + 1) + 1) + (γ * lam ^ f (k - j - 1) - 1) / 2 := by
      have := hdb (k - j - 1)
      linarith
    have hle := L7Work.factor_le β γ lam hγ.le hlam f hfm (k - j - 1)
    rw [hk] at hle hpos
    simp only
    rw [hk]
    have hstep : ((β * lam ^ f (k - j) + 1) + (γ * lam ^ f (k - j - 1) - 1) / 2) ^ Δ ≤
        A ^ Δ * lam ^ (Δ * f (k - j)) := by
      calc ((β * lam ^ f (k - j) + 1) + (γ * lam ^ f (k - j - 1) - 1) / 2) ^ Δ
          ≤ (A * lam ^ f (k - j)) ^ Δ := Real.rpow_le_rpow hpos.le hle hΔ.le
        _ = A ^ Δ * lam ^ (Δ * f (k - j)) := by
          rw [Real.mul_rpow hA0.le (Real.rpow_nonneg hlam0.le _), ← Real.rpow_mul hlam0.le,
            mul_comm (f (k - j)) Δ]
    have hbase : 0 ≤ Λ * ((β * lam ^ f (k - j) + 1) + (γ * lam ^ f (k - j - 1) - 1) / 2) ^ Δ := by
      have := Real.rpow_nonneg hpos.le Δ
      positivity
    calc (Λ * ((β * lam ^ f (k - j) + 1) + (γ * lam ^ f (k - j - 1) - 1) / 2) ^ Δ) ^ (2 ^ j)
        ≤ (Λ * (A ^ Δ * lam ^ (Δ * f (k - j)))) ^ (2 ^ j) := by
          apply pow_le_pow_left₀ hbase
          exact mul_le_mul_of_nonneg_left hstep hΛ.le
      _ = (Λ * A ^ Δ) ^ (2 ^ j) * lam ^ (Δ * (f (k - j) * (2 : ℝ) ^ j)) := by
          rw [← mul_assoc, mul_pow]
          congr 1
          rw [show Δ * (f (k - j) * (2 : ℝ) ^ j) = Δ * f (k - j) * ((2 ^ j : ℕ) : ℝ) by
            push_cast; ring]
          rw [Real.rpow_mul_natCast hlam0.le]
  have hCP : clusterProduct Λ Δ (fun k => γ * lam ^ f k - 1) (fun k => β * lam ^ f (k + 1) + 1) k ≤
      (Λ * A ^ Δ) ^ (2 ^ k - 1) * lam ^ (Δ * (c * 2 ^ k + M)) := by
    unfold clusterProduct
    calc ∏ j ∈ Finset.range k,
          (Λ * ((fun k => β * lam ^ f (k + 1) + 1) (k - j - 1) +
            (fun k => γ * lam ^ f k - 1) (k - j - 1) / 2) ^ Δ) ^ (2 ^ j)
        ≤ ∏ j ∈ Finset.range k, (Λ * A ^ Δ) ^ (2 ^ j) * lam ^ (Δ * (f (k - j) * (2 : ℝ) ^ j)) := by
          apply Finset.prod_le_prod
          · intro j hj
            have hj' := Finset.mem_range.mp hj
            have hpos : 0 < (β * lam ^ f (k - j - 1 + 1) + 1) + (γ * lam ^ f (k - j - 1) - 1) / 2 := by
              have := hdb (k - j - 1)
              linarith
            have := Real.rpow_nonneg hpos.le Δ
            simp only
            positivity
          · exact hfac
      _ = (Λ * A ^ Δ) ^ (∑ j ∈ Finset.range k, 2 ^ j) *
            lam ^ (Δ * ∑ j ∈ Finset.range k, f (k - j) * (2 : ℝ) ^ j) := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.mul_sum,
            Real.rpow_sum_of_pos hlam0]
      _ ≤ (Λ * A ^ Δ) ^ (2 ^ k - 1) * lam ^ (Δ * (c * 2 ^ k + M)) := by
          rw [L7Work.geom_two]
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hΛA.le _)
          apply Real.rpow_le_rpow_of_exponent_le hlam.le
          exact mul_le_mul_of_nonneg_left (hsum k) hΔ.le
  -- combine
  have hpt' : pt ^ (2 ^ k) ≤ (ξ * p) ^ (2 ^ k) := pow_le_pow_left₀ hpt hptp _
  have hX : 0 < ξ * Λ * lam ^ (c * Δ) * A ^ Δ := by
    have : 0 < lam ^ (c * Δ) := Real.rpow_pos_of_pos hlam0 _
    have : (0 : ℝ) < ξ := by linarith
    positivity
  have hdiv : p / (1 / (ξ * Λ * lam ^ (c * Δ) * A ^ Δ)) = p * (ξ * Λ * lam ^ (c * Δ) * A ^ Δ) := by
    rw [one_div, div_inv_eq_mul]
  rw [hdiv]
  have hpow : (Λ * A ^ Δ) ^ (2 ^ k - 1) * (Λ * A ^ Δ) = (Λ * A ^ Δ) ^ (2 ^ k) := by
    rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
  have hlamsplit : lam ^ (Δ * (c * 2 ^ k + M)) = (lam ^ (c * Δ)) ^ (2 ^ k) * lam ^ (Δ * M) := by
    rw [show Δ * (c * 2 ^ k + M) = c * Δ * ((2 ^ k : ℕ) : ℝ) + Δ * M by push_cast; ring,
      Real.rpow_add hlam0, Real.rpow_mul_natCast hlam0.le]
  calc pt ^ (2 ^ k) *
        clusterProduct Λ Δ (fun k => γ * lam ^ f k - 1) (fun k => β * lam ^ f (k + 1) + 1) k
      ≤ (ξ * p) ^ (2 ^ k) * ((Λ * A ^ Δ) ^ (2 ^ k - 1) * lam ^ (Δ * (c * 2 ^ k + M))) := by
        apply mul_le_mul hpt' hCP
        · unfold clusterProduct
          apply Finset.prod_nonneg
          intro j hj
          have hpos : 0 < (β * lam ^ f (k - j - 1 + 1) + 1) + (γ * lam ^ f (k - j - 1) - 1) / 2 := by
            have := hdb (k - j - 1)
            linarith
          have := Real.rpow_nonneg hpos.le Δ
          simp only
          positivity
        · have : (0 : ℝ) < ξ := by linarith
          positivity
    _ = lam ^ (Δ * M) / (Λ * A ^ Δ) * (p * (ξ * Λ * lam ^ (c * Δ) * A ^ Δ)) ^ (2 ^ k) := by
        rw [hlamsplit, show p * (ξ * Λ * lam ^ (c * Δ) * A ^ Δ) =
          (ξ * p) * (Λ * A ^ Δ) * lam ^ (c * Δ) by ring,
          mul_pow ((ξ * p) * (Λ * A ^ Δ)) (lam ^ (c * Δ)), mul_pow (ξ * p) (Λ * A ^ Δ), ← hpow,
          div_mul_eq_mul_div, eq_div_iff hΛA.ne']
        ring
