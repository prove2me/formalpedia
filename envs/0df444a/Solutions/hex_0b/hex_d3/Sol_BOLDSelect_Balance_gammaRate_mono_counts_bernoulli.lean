-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_mono_counts_bernoulli
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T17:02:05.216685+00:00
-- url     : https://prove2.me/submissions/0efe5793-95aa-46fc-b947-ec45348a3235

import Theorems.hex_7b.hex_0a.Thm_BOLDSelect_Balance_gammaRate_mono_counts
import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma mc_ber_meas (θ : ℝ) (hθ : 0 < θ ∧ θ < 1) :
    let μ : Measure ℝ := ENNReal.ofReal (1 - θ) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal θ • Measure.dirac (1 : ℝ)
    IsProbabilityMeasure μ ∧ Integrable id μ ∧ ∫ t, t ∂μ = θ := by
  intro μ
  have hi : ∀ (a : ℝ) (r : ℝ≥0∞), r ≠ ⊤ → Integrable (fun t : ℝ => t) (r • Measure.dirac a) := fun a r hr =>
    (integrable_dirac (by simp)).smul_measure hr
  refine ⟨⟨?_⟩, (hi 0 _ ENNReal.ofReal_ne_top).add_measure (hi 1 _ ENNReal.ofReal_ne_top), ?_⟩
  · simp only [μ, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith [hθ.2]) hθ.1.le]
    simp
  · simp only [μ]
    rw [integral_add_measure (hi 0 _ ENNReal.ofReal_ne_top) (hi 1 _ ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (by linarith [hθ.2]), ENNReal.toReal_ofReal hθ.1.le]
    simp

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N N' : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M)
    (hθx : 0 < θ x ∧ θ x < 1) (hθy : 0 < θ y ∧ θ y < 1)
    (hNx : N x ≤ N' x) (hNy : N y ≤ N' y) :
    gammaRate Fam N θ x y ≤ gammaRate Fam N' θ x y := by
  have hF : ∀ z, 0 < θ z ∧ θ z < 1 → Fam z (θ z) =
      ENNReal.ofReal (1 - θ z) • Measure.dirac (0 : ℝ) + ENNReal.ofReal (θ z) • Measure.dirac (1 : ℝ) := by
    intro z hz
    rw [hFam, min_eq_right hz.2.le, max_eq_right hz.1.le]
  have hdom : ∀ z (u t : ℝ), (0 < u ∧ u < 1) → (0 < t ∧ t < 1) → (u, t) ∈ effDom Fam z := by
    intro z u t hu ht
    unfold effDom
    have hopen : IsOpen {p : ℝ × ℝ | (0 < p.1 ∧ p.1 < 1) ∧ (0 < p.2 ∧ p.2 < 1)} :=
      ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)).inter
        ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
    refine interior_maximal ?_ hopen ⟨hu, ht⟩
    intro p hp
    simp only [Set.mem_ofPred_eq]
    rw [rateI_bernoulli Fam hFam z p.1 p.2 hp.1 hp.2]
    exact EReal.coe_ne_top _
  have hmem : ∀ u ∈ uIcc (θ x) (θ y), 0 < u ∧ u < 1 := by
    intro u hu
    have h1 := (Set.uIcc_subset_Icc ⟨hθx.1.le, hθx.2.le⟩ ⟨hθy.1.le, hθy.2.le⟩ :
      uIcc (θ x) (θ y) ⊆ Icc 0 1)
    rcases le_total (θ x) (θ y) with h | h
    · rw [uIcc_of_le h] at hu
      exact ⟨lt_of_lt_of_le hθx.1 hu.1, lt_of_le_of_lt hu.2 hθy.2⟩
    · rw [uIcc_of_ge h] at hu
      exact ⟨lt_of_lt_of_le hθy.1 hu.1, lt_of_le_of_lt hu.2 hθx.2⟩
  obtain ⟨px, ix, mx⟩ := mc_ber_meas (θ x) hθx
  obtain ⟨py, iy, my⟩ := mc_ber_meas (θ y) hθy
  rw [← hF x hθx] at px ix mx
  rw [← hF y hθy] at py iy my
  exact gammaRate_mono_counts Fam N N' θ x y px ix mx py iy my
    (fun u hu => hdom x u _ (hmem u hu) hθx) (fun u hu => hdom y u _ (hmem u hu) hθy) hNx hNy


