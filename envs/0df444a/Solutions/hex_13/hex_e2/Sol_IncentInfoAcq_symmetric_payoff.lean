-- Prove2me | solution 1 for IncentInfoAcq.symmetric_payoff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:19:04.782483+00:00
-- url     : https://prove2.me/submissions/09bdfff4-06b8-4493-bbeb-7af7fa73dc1f

import Theorems.hex_07.hex_49.Thm_IncentInfoAcq_lemma_5

open IncentInfoAcq MeasureTheory Set Filter Topology
private lemma density_integrable {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {l : ℝ} (hl : 0 < l)
    (s : ℝ) : Integrable (fun x => sigDens ϕ x s l) :=
  ((hϕ.2.2.1.comp_mul_left' hl.ne').comp_sub_right s).const_mul l

private lemma weighted_integral {ϕ t : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (ht : IsAdmissible t)
    {u : ℝ} (hu : 0 ≤ u) : Integrable (fun x => t x * sigDens ϕ x 0 u) ∧
      Ehat ϕ u t = ∫ x, t x * sigDens ϕ x 0 u := by
  rcases hu.eq_or_lt with hz|hp
  · simp [← hz, Ehat, sigDens]
  refine ⟨?_, by simp [Ehat, hp, reportPayoff]⟩
  refine (density_integrable hϕ hp 0).mono' (ht.1.aestronglyMeasurable.mul (density_integrable hϕ hp 0).aestronglyMeasurable) ?_
  refine Eventually.of_forall fun x => ?_
  have hn : 0 ≤ sigDens ϕ x 0 u := mul_nonneg hu (hϕ.2.1 _)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ht.2.1 x).1 hn)]
  exact mul_le_of_le_one_left hn (ht.2.1 x).2

theorem solution (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (t : ℝ → ℝ)
    (ht : IsAdmissible t) (l : ℝ) (hl : 0 < l) :
    ∃ u : ℝ → ℝ, IsAdmissible u ∧ (∀ x, u (-x) = u x) ∧
      (∀ μ, 0 ≤ μ → Ehat ϕ μ u ≤ E ϕ μ t) ∧ Ehat ϕ l u = E ϕ l t := by
  obtain ⟨b, hb⟩ := lemma_5 ϕ hϕ t ht 0 l hl
  let v : ℝ → ℝ := fun x => t (x - b)
  have hv : IsAdmissible v := by
    refine ⟨ht.1.comp (measurable_id.sub_const b), fun x => ht.2.1 _, ?_⟩
    simpa [v, sub_eq_add_neg, Function.comp_def] using
      ht.2.2.comp (Homeomorph.addRight (-b)).isClosedEmbedding.tendsto_cocompact
  let w : ℝ → ℝ := fun x => v (-x)
  have hw : IsAdmissible w := ⟨hv.1.comp measurable_neg, fun x => hv.2.1 _,
    hv.2.2.comp (Homeomorph.neg ℝ).isClosedEmbedding.tendsto_cocompact⟩
  let u : ℝ → ℝ := fun x => (v x + w x) / 2
  have hu : IsAdmissible u := by
    refine ⟨(hv.1.add hw.1).div_const _, fun x => ?_, ?_⟩
    · dsimp [u]
      constructor <;> linarith [(hv.2.1 x).1, (hv.2.1 x).2, (hw.2.1 x).1, (hw.2.1 x).2]
    · simpa [u] using (hv.2.2.add hw.2.2).div_const (2:ℝ)
  have he (μ : ℝ) (hμ : 0 ≤ μ) : Ehat ϕ μ u = reportPayoff ϕ μ t b := by
    rw [(weighted_integral hϕ hu hμ).2]
    have hneg : (∫ x, w x * sigDens ϕ x 0 μ) = ∫ x, v x * sigDens ϕ x 0 μ := by
      simpa [w, sigDens, hϕ.2.2.2.2.1] using
        (integral_neg_eq_self (fun x => v x * sigDens ϕ x 0 μ) (μ := volume))
    simp only [u, div_mul_eq_mul_div, add_mul, integral_div,
      integral_add (weighted_integral hϕ hv hμ).1 (weighted_integral hϕ hw hμ).1, hneg]
    change (_ + _) / 2 = ∫ x, v x * sigDens ϕ x 0 μ
    ring
  refine ⟨u, hu, fun x => by simp [u, w, add_comm], ?_, ?_⟩
  · intro μ hμ
    rw [he μ hμ]
    rcases hμ.eq_or_lt with h | hp
    · simp [← h, E, reportPayoff, sigDens]
    obtain ⟨a, ha⟩ := lemma_5 ϕ hϕ t ht 0 μ hp
    rw [E, if_pos hp]
    exact le_csSup ⟨reportPayoff ϕ μ t a, by rintro _ ⟨y,rfl⟩; exact ha y⟩ ⟨b,rfl⟩
  · rw [he l hl.le, E, if_pos hl]
    have hgreat : IsGreatest (Set.range (reportPayoff ϕ l t)) (reportPayoff ϕ l t b) :=
      ⟨⟨b,rfl⟩, by rintro _ ⟨y,rfl⟩; exact hb y⟩
    exact hgreat.csSup_eq.symm
