-- Prove2me | solution 1 for BOLDSelect.Balance.pics_rate_eq_pairwise_inf
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T15:11:52.381847+00:00
-- url     : https://prove2.me/submissions/ca87b335-5bed-4b9f-8c19-3659a6339fa5

import Theorems.hex_99.hex_62.Thm_BOLDSelect_Balance_pics_rate_general
import Theorems.hex_98.hex_23.Thm_BOLDSelect_Balance_pairwise_rate_inf_eq_legendre

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

lemma pr_leg_nonneg (F : Measure ℝ) [IsProbabilityMeasure F] (v : ℝ) :
    0 ≤ (BellWilliams2001.ThresholdPolicy.legendre
      (BellWilliams2001.ThresholdPolicy.logMGF F id) v).toReal := by
  apply EReal.toReal_nonneg
  have h0 : BellWilliams2001.ThresholdPolicy.logMGF F id 0 = 0 := by
    unfold BellWilliams2001.ThresholdPolicy.logMGF
    simp
  unfold BellWilliams2001.ThresholdPolicy.legendre
  refine le_trans ?_ (le_iSup _ (0 : ℝ))
  rw [h0]; simp

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Fam : Fin M → ℝ → Measure ℝ) (μ : Fin M → ℝ)
    (hprob : ∀ x, IsProbabilityMeasure (Fam x (μ x)))
    (hmean : ∀ x, ∫ t, t ∂(Fam x (μ x)) = μ x)
    (h0 : ∀ x, (0 : ℝ) ∈ interior (integrableExpSet id (Fam x (μ x))))
    (hnd : ∀ x, ∀ c : ℝ, Fam x (μ x) {c}ᶜ ≠ 0)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (xstar : Fin M) (hne : ∃ x, x ≠ xstar)
    (N : Fin M → ℕ → ℕ) (β : Fin M → ℝ) (hβ : ∀ x, 0 < β x)
    (hN : ∀ x, Tendsto (fun n : ℕ => (N x n : ℝ) / n) atTop (𝓝 (β x)))
    (lstar l u : Fin M → ℝ)
    (hlstar : ∀ x, x ≠ xstar → lstar x ∈ interior (integrableExpSet id (Fam xstar (μ xstar))))
    (hl : ∀ x, x ≠ xstar → l x ∈ interior (integrableExpSet id (Fam x (μ x))))
    (hustar : ∀ x, x ≠ xstar → deriv (cgf id (Fam xstar (μ xstar))) (lstar x) = u x)
    (hu : ∀ x, x ≠ xstar → deriv (cgf id (Fam x (μ x))) (l x) = u x)
    (hbal : ∀ x, x ≠ xstar → β xstar * lstar x + β x * l x = 0)
    (hl0 : ∀ x, x ≠ xstar → 0 ≤ l x) :
    Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
        (∑ j ∈ Finset.range (N xstar n), W xstar j ω) / N xstar n ≤
          (∑ j ∈ Finset.range (N x n), W x j ω) / N x n}) / n) atTop
      (𝓝 (⨅ x : {x : Fin M // x ≠ xstar},
        (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (β x) * rateE Fam x v (μ x)).toReal)) := by
  have h := pics_rate_general P (fun x => Fam x (μ x)) W hW xstar hne hnd N β hβ hN lstar l u
    hlstar hl hustar hu hbal hl0
  convert h using 3
  funext x
  have := hprob xstar
  have := hprob x.1
  obtain ⟨-, hinf⟩ := pairwise_rate_inf_eq_legendre (Fam xstar (μ xstar)) (Fam x.1 (μ x.1))
    (μ xstar) (μ x.1) (hmean xstar) (hmean x.1) (h0 xstar) (h0 x.1) (hnd xstar) (hnd x.1)
    (lstar x.1) (l x.1) (u x.1) (hlstar x.1 x.2) (hl x.1 x.2) (hustar x.1 x.2) (hu x.1 x.2)
    (β xstar) (β x.1) (hβ xstar) (hβ x.1).le (hbal x.1 x.2) (hl0 x.1 x.2)
  have e : (⨅ v ∈ Icc (μ x.1) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
      ENNReal.ofReal (β x.1) * rateE Fam x.1 v (μ x.1)) =
      ENNReal.ofReal (β xstar * (lstar x.1 * u x.1 - cgf id (Fam xstar (μ xstar)) (lstar x.1)) +
        β x.1 * (l x.1 * u x.1 - cgf id (Fam x.1 (μ x.1)) (l x.1))) := hinf
  have ex : (BellWilliams2001.ThresholdPolicy.legendre
        (BellWilliams2001.ThresholdPolicy.logMGF (Fam xstar (μ xstar)) id) (u x.1)).toReal =
      lstar x.1 * u x.1 - cgf id (Fam xstar (μ xstar)) (lstar x.1) := by
    rw [← hustar x.1 x.2, legendre_logMGF_at_tilted_mean _ _ (hlstar x.1 x.2), EReal.toReal_coe]
  have ey : (BellWilliams2001.ThresholdPolicy.legendre
        (BellWilliams2001.ThresholdPolicy.logMGF (Fam x.1 (μ x.1)) id) (u x.1)).toReal =
      l x.1 * u x.1 - cgf id (Fam x.1 (μ x.1)) (l x.1) := by
    rw [← hu x.1 x.2, legendre_logMGF_at_tilted_mean _ _ (hl x.1 x.2), EReal.toReal_coe]
  have n1 := pr_leg_nonneg (Fam xstar (μ xstar)) (u x.1)
  have n2 := pr_leg_nonneg (Fam x.1 (μ x.1)) (u x.1)
  rw [ex] at n1
  rw [ey] at n2
  rw [e, ENNReal.toReal_ofReal (by have := hβ xstar; have := hβ x.1; positivity), ex, ey]


