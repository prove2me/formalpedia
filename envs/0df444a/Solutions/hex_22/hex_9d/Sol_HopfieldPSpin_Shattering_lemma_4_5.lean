-- Prove2me | solution 1 for HopfieldPSpin.Shattering.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T02:19:15.252165+00:00
-- url     : https://prove2.me/submissions/67967bf3-e094-4006-8772-395f5e23ab18

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open MeasureTheory
namespace HopfieldPSpin.Shattering

/-- Lemma 4.5 (p. 18): if a random variable `Y` satisfies (4.9) for every real `q ≥ 2` and
`‖Y‖₂ ≤ K` with `K > 0`, then for `u ≥ K (2e)^{p/2}`,
`P(|Y| ≥ u) ≤ exp(−(p/(2e)) (u/K)^{2/p})`. -/
theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : ℕ) (hp : 3 ≤ p) (Y : Ω → ℝ) (hY : Measurable Y)
    (h49 : ∀ q : ℝ, 2 ≤ q →
      eLpNorm Y (ENNReal.ofReal q) P ≤ ENNReal.ofReal ((q - 1) ^ ((p : ℝ) / 2)) * eLpNorm Y 2 P)
    (K : ℝ) (hK : 0 < K) (hYK : eLpNorm Y 2 P ≤ ENNReal.ofReal K)
    (u : ℝ) (hu : K * (2 * Real.exp 1) ^ ((p : ℝ) / 2) ≤ u) :
    P {ω | u ≤ |Y ω|} ≤
      ENNReal.ofReal (Real.exp (-((p : ℝ) / (2 * Real.exp 1) * (u / K) ^ (2 / (p : ℝ)))))  := by
  classical
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have he : (2 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have hu0 : 0 < u := by
    have : 0 < K * (2 * Real.exp 1) ^ ((p : ℝ) / 2) := by positivity
    linarith
  set s : ℝ := (u / K) ^ (2 / (p : ℝ)) with hs
  have hspos : 0 < s := by simp only [hs]; positivity
  have hsp : s ^ ((p : ℝ) / 2) = u / K := by
    simp only [hs]
    rw [← Real.rpow_mul (by positivity)]
    have : 2 / (p : ℝ) * ((p : ℝ) / 2) = 1 := by field_simp
    rw [this, Real.rpow_one]
  have hsge : 2 * Real.exp 1 ≤ s := by
    have h1 : (2 * Real.exp 1) ^ ((p : ℝ) / 2) ≤ u / K := by rw [le_div_iff₀ hK]; linarith
    calc 2 * Real.exp 1 = ((2 * Real.exp 1) ^ ((p : ℝ) / 2)) ^ (2 / (p : ℝ)) := by
          rw [← Real.rpow_mul (by positivity)]
          have : (p : ℝ) / 2 * (2 / (p : ℝ)) = 1 := by field_simp
          rw [this, Real.rpow_one]
      _ ≤ (u / K) ^ (2 / (p : ℝ)) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  set q : ℝ := s / Real.exp 1 with hq
  have hq2 : 2 ≤ q := by rw [hq, le_div_iff₀ (Real.exp_pos 1)]; linarith
  have hqpos : 0 < q := by linarith
  set A : ℝ := (q - 1) ^ ((p : ℝ) / 2) * K with hA
  have hq1pos : 0 < q - 1 := by linarith
  have hApos : 0 < A := by simp only [hA]; positivity
  have hnorm : eLpNorm Y (ENNReal.ofReal q) P ≤ ENNReal.ofReal A := by
    calc _ ≤ ENNReal.ofReal ((q - 1) ^ ((p : ℝ) / 2)) * eLpNorm Y 2 P := h49 q hq2
      _ ≤ ENNReal.ofReal ((q - 1) ^ ((p : ℝ) / 2)) * ENNReal.ofReal K := mul_le_mul' (le_refl _) hYK
      _ = ENNReal.ofReal A := (ENNReal.ofReal_mul (by positivity)).symm
  have hset : {ω | u ≤ |Y ω|} = {ω | ENNReal.ofReal u ≤ ‖Y ω‖ₑ} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    rw [Real.enorm_eq_ofReal_abs]
    exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).symm
  have hmk := meas_ge_le_mul_pow_eLpNorm_enorm (μ := P) (p := ENNReal.ofReal q) (f := Y)
    (ε := ENNReal.ofReal u) (ENNReal.ofReal_pos.2 hqpos).ne' ENNReal.ofReal_ne_top
    hY.aestronglyMeasurable (ENNReal.ofReal_pos.2 hu0).ne' (fun h => absurd h ENNReal.ofReal_ne_top)
  rw [hset]
  refine hmk.trans ?_
  rw [ENNReal.toReal_ofReal hqpos.le]
  have hAu : A / u ≤ Real.exp (-((p : ℝ) / 2)) := by
    have h1 : (q - 1) ^ ((p : ℝ) / 2) ≤ q ^ ((p : ℝ) / 2) :=
      Real.rpow_le_rpow hq1pos.le (by linarith) (by positivity)
    have h2 : q ^ ((p : ℝ) / 2) = (u / K) / Real.exp ((p : ℝ) / 2) := by
      rw [hq, Real.div_rpow hspos.le (Real.exp_pos 1).le, hsp, Real.exp_one_rpow]
    have h3 : A / u ≤ q ^ ((p : ℝ) / 2) * K / u := by
      simp only [hA]
      gcongr
    refine h3.trans (le_of_eq ?_)
    rw [h2, Real.exp_neg]
    field_simp
  calc (ENNReal.ofReal u)⁻¹ ^ q * eLpNorm Y (ENNReal.ofReal q) P ^ q
      ≤ (ENNReal.ofReal u)⁻¹ ^ q * (ENNReal.ofReal A) ^ q := by gcongr
    _ = ENNReal.ofReal ((A / u) ^ q) := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hqpos.le, ← ENNReal.ofReal_inv_of_pos hu0,
          ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) hqpos.le]
        congr 2
        ring
    _ ≤ ENNReal.ofReal (Real.exp (-((p : ℝ) / (2 * Real.exp 1) * (u / K) ^ (2 / (p : ℝ))))) := by
        apply ENNReal.ofReal_le_ofReal
        calc (A / u) ^ q ≤ (Real.exp (-((p : ℝ) / 2))) ^ q :=
              Real.rpow_le_rpow (by positivity) hAu hqpos.le
          _ = Real.exp (-((p : ℝ) / 2) * q) := by rw [← Real.exp_mul]
          _ = Real.exp (-((p : ℝ) / (2 * Real.exp 1) * (u / K) ^ (2 / (p : ℝ)))) := by
              congr 1
              rw [hq]
              field_simp
              first | rfl | simp [hs]


end HopfieldPSpin.Shattering

