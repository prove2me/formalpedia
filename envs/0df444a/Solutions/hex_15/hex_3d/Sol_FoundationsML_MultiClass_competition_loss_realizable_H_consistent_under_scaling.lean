-- Prove2me | solution 1 for FoundationsML.MultiClass.competition_loss_realizable_H_consistent_under_scaling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:59:07.188152+00:00
-- url     : https://prove2.me/submissions/257bed74-a9b9-4569-9a97-17fdefcdc30c

import Mathlib

open MeasureTheory Filter Topology Finset

theorem solution :
    (∀ {X : Type*} [MeasurableSpace X] {k : ℕ} (_hk : 2 ≤ k)
      (P : Measure (X × Fin k)) [IsProbabilityMeasure P]
      (H : Set (X → ℝ)) (_hHm : ∀ a ∈ H, Measurable a)
      (_hHs : ∀ a ∈ H, ∀ c : ℝ, (fun x => c * a x) ∈ H)
      (ℓ : ℝ → ℝ) (_hℓm : Monotone ℓ) (_hℓ0 : ∀ t, 0 ≤ ℓ t) (_hℓlim : Tendsto ℓ atBot (𝓝 0))
      (_hℓpos : 0 < ℓ 0),
      let L : (Fin k → X → ℝ) → X × Fin k → ℝ := fun a p =>
        univ.sup' (univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩) (fun j => if j = p.2 then 0 else ℓ (a j p.1 - a p.2 p.1))
      let R : (Fin k → X → ℝ) → ENNReal := fun a => ∫⁻ p, ENNReal.ofReal (L a p) ∂P
      let err : (Fin k → X → ℝ) → ENNReal := fun a =>
        P {p | ∃ j, j ≠ p.2 ∧ a p.2 p.1 ≤ a j p.1}
      (∃ h : Fin k → X → ℝ, (∀ i, h i ∈ H) ∧ ∀ᵐ p ∂P, ∀ j, j ≠ p.2 → h j p.1 < h p.2 p.1) →
        (⨅ (a : Fin k → X → ℝ) (_ : ∀ i, a i ∈ H), R a) = 0 ∧
        ∀ ε > 0, ∃ δ > 0, ∀ g : Fin k → X → ℝ, (∀ i, g i ∈ H) →
          R g ≤ (⨅ (a : Fin k → X → ℝ) (_ : ∀ i, a i ∈ H), R a) + ENNReal.ofReal δ →
          err g ≤ ENNReal.ofReal ε) ∧
    (∃ (P : Measure (Unit × Fin 2)) (_ : IsProbabilityMeasure P) (h g : Fin 2 → Unit → ℝ),
      (∀ᵐ p ∂P, ∀ j, j ≠ p.2 → h j p.1 < h p.2 p.1) ∧
      (∫⁻ p, ENNReal.ofReal (univ.sup' univ_nonempty (fun j => if j = p.2 then 0 else
          max 0 (g j p.1 - g p.2 p.1))) ∂P) = 0 ∧
      P {p | ∃ j, j ≠ p.2 ∧ g p.2 p.1 ≤ g j p.1} = 1) := by
  refine ⟨?_, ?_⟩
  · intro X _ k hk P _ H hHm hHs ℓ hℓm hℓ0 hℓlim hℓpos L R err hreal
    obtain ⟨h, hH, hae⟩ := hreal
    have hℓmeas : Measurable ℓ := hℓm.measurable
    have hTm : ∀ a : Fin k → X → ℝ, (∀ i, Measurable (a i)) → ∀ j,
        Measurable (fun p : X × Fin k => if j = p.2 then 0 else ℓ (a j p.1 - a p.2 p.1)) := by
      intro a ha j
      refine Measurable.ite (measurableSet_eq_fun measurable_const measurable_snd)
        measurable_const (hℓmeas.comp ?_)
      refine ((ha j).comp measurable_fst).sub ?_
      exact measurable_from_prod_countable_left (f := fun p : X × Fin k => a p.2 p.1)
        fun i => ha i
    have hLm : ∀ a : Fin k → X → ℝ, (∀ i, Measurable (a i)) → Measurable (L a) := by
      intro a ha
      have := Finset.measurable_sup' (univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩ : (univ : Finset (Fin k)).Nonempty)
        (f := fun j (p : X × Fin k) => if j = p.2 then 0 else ℓ (a j p.1 - a p.2 p.1)) (fun j _ => hTm a ha j)
      convert this using 1
      funext p; rw [Finset.sup'_apply]
    have hLnn : ∀ a p, 0 ≤ L a p := by
      intro a p
      refine le_trans ?_ (le_sup' _ (mem_univ p.2))
      simp
    -- scaled realizer
    set hn : ℕ → Fin k → X → ℝ := fun n i x => (n : ℝ) * h i x with hhn
    have hnH : ∀ n i, hn n i ∈ H := fun n i => hHs _ (hH i) n
    have hRn : Tendsto (fun n => R (hn n)) atTop (𝓝 0) := by
      have := tendsto_lintegral_of_dominated_convergence (μ := P)
        (F := fun n p => ENNReal.ofReal (L (hn n) p)) (f := fun _ => 0)
        (fun _ => ENNReal.ofReal (ℓ 0))
        (fun n => (hLm _ fun i => hHm _ (hnH n i)).ennreal_ofReal)
        (fun n => by
          filter_upwards [hae] with p hp
          refine ENNReal.ofReal_le_ofReal (sup'_le _ _ fun j _ => ?_)
          split_ifs with hj
          · exact (hℓ0 0)
          · apply hℓm
            have := hp j hj
            simp only [hhn]
            nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
        (by simp)
        (by
          filter_upwards [hae] with p hp
          have hlim : Tendsto (fun n => L (hn n) p) atTop (𝓝 0) := by
            have hsum : Tendsto (fun n => ∑ j, (if j = p.2 then 0 else
                ℓ (hn n j p.1 - hn n p.2 p.1))) atTop (𝓝 0) := by
              have : (0 : ℝ) = ∑ _j : Fin k, (0 : ℝ) := by simp
              rw [this]
              refine tendsto_finsetSum _ fun j _ => ?_
              by_cases hj : j = p.2
              · simp only [hj, if_true]; simp
              · simp only [hj, if_false, hhn]
                have hgt : 0 < h p.2 p.1 - h j p.1 := by linarith [hp j hj]
                have : (fun n : ℕ => ℓ ((n : ℝ) * h j p.1 - (n : ℝ) * h p.2 p.1)) =
                    fun n : ℕ => ℓ (-((n : ℝ) * (h p.2 p.1 - h j p.1))) := by
                  funext n; ring_nf
                rw [this]
                exact hℓlim.comp (tendsto_neg_atTop_atBot.comp
                  ((tendsto_natCast_atTop_atTop).atTop_mul_const hgt))
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
              (fun n => hLnn _ p) (fun n => sup'_le _ _ fun j _ => ?_)
            refine Finset.single_le_sum (f := fun j => if j = p.2 then 0 else
                ℓ (hn n j p.1 - hn n p.2 p.1)) (fun j _ => ?_) (mem_univ j)
            split_ifs
            · exact le_rfl
            · exact hℓ0 _
          have := (ENNReal.continuous_ofReal.tendsto 0).comp hlim
          rw [ENNReal.ofReal_zero] at this
          exact this)
      simpa using this
    have hinf : (⨅ (a : Fin k → X → ℝ) (_ : ∀ i, a i ∈ H), R a) = 0 := by
      refine le_antisymm (ge_of_tendsto' hRn fun n => ?_) bot_le
      exact iInf₂_le (hn n) (hnH n)
    refine ⟨hinf, fun ε hε => ⟨ε * ℓ 0, mul_pos hε hℓpos, fun g hg hRg => ?_⟩⟩
    rw [hinf, zero_add] at hRg
    have hgm : Measurable (L g) := hLm g fun i => hHm _ (hg i)
    have hsub : {p : X × Fin k | ∃ j, j ≠ p.2 ∧ g p.2 p.1 ≤ g j p.1} ⊆
        {p | ENNReal.ofReal (ℓ 0) ≤ ENNReal.ofReal (L g p)} := by
      rintro p ⟨j, hj, hle⟩
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_sup' _ (mem_univ j)))
      simp only [if_neg hj]
      exact hℓm (by linarith)
    have hmark := mul_meas_ge_le_lintegral₀ (μ := P) hgm.ennreal_ofReal.aemeasurable
      (ENNReal.ofReal (ℓ 0))
    have h1 : ENNReal.ofReal (ℓ 0) * err g ≤ ENNReal.ofReal (ℓ 0) * ENNReal.ofReal ε := by
      calc ENNReal.ofReal (ℓ 0) * err g
          ≤ ENNReal.ofReal (ℓ 0) * P {p | ENNReal.ofReal (ℓ 0) ≤ ENNReal.ofReal (L g p)} :=
            by gcongr; exact measure_mono hsub
        _ ≤ R g := hmark
        _ ≤ ENNReal.ofReal (ε * ℓ 0) := hRg
        _ = ENNReal.ofReal (ℓ 0) * ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_mul hℓpos.le, mul_comm]
    exact (ENNReal.mul_le_mul_iff_right (by simpa using hℓpos) ENNReal.ofReal_ne_top).1 h1
  · refine ⟨Measure.dirac ((), 0), inferInstance, fun i _ => if i = 0 then 1 else 0,
      fun _ _ => 0, ?_, ?_, ?_⟩
    · rw [ae_dirac_iff (by measurability)]
      intro j hj
      fin_cases j
      · exact absurd rfl hj
      · simp
    · simp
    · rw [Measure.dirac_apply' _ (by measurability)]
      simp only [Set.indicator,  Pi.one_apply]
      rw [if_pos ⟨1, by decide, le_rfl⟩]
