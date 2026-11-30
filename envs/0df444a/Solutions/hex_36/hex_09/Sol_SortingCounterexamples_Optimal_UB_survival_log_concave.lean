-- Prove2me | solution 1 for SortingCounterexamples.Optimal.UB.survival_log_concave
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:44:32.716495+00:00
-- url     : https://prove2.me/submissions/8ce7a1b6-9cb6-4588-aff2-e172ea9920b5

import Mathlib
import Definitions.hex_56.hex_18.Def_LogConcaveOn
import Theorems.hex_fd.hex_4b.Thm_ConvexOptimization_prekopa_marginal_log_concave

open MeasureTheory

theorem solution {n : ℕ} (p : (Fin n → ℝ) → ℝ) (hmeas : Measurable p)
    (hlc : ConvexOptimization.LogConcaveOn Set.univ p) (hint : Integrable p)
    (a : Fin n → ℝ) :
    ConvexOptimization.LogConcaveOn Set.univ
      (fun t : ℝ => ∫ x in {x : Fin n → ℝ | t ≤ ∑ i, a i * x i}, p x) := by
  classical
  let f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin n) → ℝ := fun z =>
    if WithLp.ofLp z.1 0 ≤ ∑ i, a i * WithLp.ofLp z.2 i then p (WithLp.ofLp z.2) else 0
  have hp0 : ∀ x, 0 ≤ p x := fun x => hlc.1 x (Set.mem_univ _)
  have hf0 : ∀ z, 0 ≤ f z := by
    intro z; simp only [f]; split_ifs
    · exact hp0 _
    · exact le_refl _
  have hofLp : Measurable (fun y : EuclideanSpace ℝ (Fin n) => WithLp.ofLp y) :=
    (PiLp.volume_preserving_ofLp (Fin n)).measurable
  have hofLp1 : Measurable (fun y : EuclideanSpace ℝ (Fin 1) => WithLp.ofLp y) :=
    (PiLp.volume_preserving_ofLp (Fin 1)).measurable
  have hf_meas : Measurable f := by
    apply Measurable.ite
    · apply measurableSet_le
      · exact (measurable_pi_apply 0).comp (hofLp1.comp measurable_fst)
      · apply Finset.measurable_sum
        intro i _
        exact measurable_const.mul ((measurable_pi_apply i).comp (hofLp.comp measurable_snd))
    · exact hmeas.comp (hofLp.comp measurable_snd)
    · exact measurable_const
  have hf_lc : ConvexOptimization.LogConcaveOn Set.univ f := by
    refine ⟨fun z _ => hf0 z, ?_⟩
    intro z1 _ z2 _ s r hs hr hsr
    rcases hs.eq_or_lt with hs0 | hs0
    · subst hs0
      have : r = 1 := by linarith
      subst this
      simp
    rcases hr.eq_or_lt with hr0 | hr0
    · subst hr0
      have : s = 1 := by linarith
      subst this
      simp
    by_cases h1 : WithLp.ofLp z1.1 0 ≤ ∑ i, a i * WithLp.ofLp z1.2 i
    · by_cases h2 : WithLp.ofLp z2.1 0 ≤ ∑ i, a i * WithLp.ofLp z2.2 i
      · have hc : WithLp.ofLp (s • z1 + r • z2).1 0 ≤
            ∑ i, a i * WithLp.ofLp (s • z1 + r • z2).2 i := by
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, WithLp.ofLp_add,
            WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have e : ∑ i, a i * (s * WithLp.ofLp z1.2 i + r * WithLp.ofLp z2.2 i) =
              s * ∑ i, a i * WithLp.ofLp z1.2 i + r * ∑ i, a i * WithLp.ofLp z2.2 i := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro i _; ring
          rw [e]
          nlinarith
        simp only [f, if_pos h1, if_pos h2, if_pos hc]
        have := hlc.2 (WithLp.ofLp z1.2) (Set.mem_univ _) (WithLp.ofLp z2.2) (Set.mem_univ _)
          s r hs hr hsr
        simpa [WithLp.ofLp_add, WithLp.ofLp_smul] using this
      · have : f z2 = 0 := by simp only [f, if_neg h2]
        rw [this, Real.zero_rpow hr0.ne', mul_zero]
        exact hf0 _
    · have : f z1 = 0 := by simp only [f, if_neg h1]
      rw [this, Real.zero_rpow hs0.ne', zero_mul]
      exact hf0 _
  have hint' : Integrable (fun y : EuclideanSpace ℝ (Fin n) => p (WithLp.ofLp y)) :=
    (PiLp.volume_preserving_ofLp (Fin n)).integrable_comp_of_integrable hint
  have hf_int : ∀ x : EuclideanSpace ℝ (Fin 1),
      Integrable (fun y : EuclideanSpace ℝ (Fin n) => f (x, y)) := by
    intro x
    refine Integrable.mono' hint' ?_ (ae_of_all _ ?_)
    · exact (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · intro y
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]
      simp only [f]; split_ifs
      · exact le_refl _
      · exact hp0 _
  have hG := ConvexOptimization.prekopa_marginal_log_concave f hf_meas hf_lc hf_int
  let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun t => WithLp.toLp 2 (fun _ => t)
  have hFG : ∀ t : ℝ, (∫ x in {x : Fin n → ℝ | t ≤ ∑ i, a i * x i}, p x) =
      ∫ y : EuclideanSpace ℝ (Fin n), f (u t, y) := by
    intro t
    have hS : MeasurableSet {x : Fin n → ℝ | t ≤ ∑ i, a i * x i} := by
      apply measurableSet_le measurable_const
      apply Finset.measurable_sum; intro i _
      exact measurable_const.mul (measurable_pi_apply i)
    rw [← integral_indicator hS]
    have := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp'
      (g := fun x => Set.indicator {x : Fin n → ℝ | t ≤ ∑ i, a i * x i} p x)
    rw [← this]
    apply integral_congr_ae
    refine ae_of_all _ (fun y => ?_)
    simp only [f, u, Set.indicator_apply, Set.mem_ofPred_eq]
    rfl
  refine ⟨fun t _ => ?_, ?_⟩
  · show 0 ≤ ∫ x in {x : Fin n → ℝ | t ≤ ∑ i, a i * x i}, p x
    rw [hFG]; exact hG.1 _ (Set.mem_univ _)
  · intro t1 _ t2 _ s r hs hr hsr
    show (∫ x in {x : Fin n → ℝ | t1 ≤ ∑ i, a i * x i}, p x) ^ s *
        (∫ x in {x : Fin n → ℝ | t2 ≤ ∑ i, a i * x i}, p x) ^ r ≤
        ∫ x in {x : Fin n → ℝ | s • t1 + r • t2 ≤ ∑ i, a i * x i}, p x
    rw [hFG, hFG, hFG]
    have hu : u (s • t1 + r • t2) = s • u t1 + r • u t2 := by
      ext i; simp [u]
    rw [hu]
    exact hG.2 (u t1) (Set.mem_univ _) (u t2) (Set.mem_univ _) s r hs hr hsr
