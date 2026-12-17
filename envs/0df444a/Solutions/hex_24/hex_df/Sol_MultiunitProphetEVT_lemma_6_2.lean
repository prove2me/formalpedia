-- Prove2me | solution 1 for MultiunitProphetEVT.lemma_6_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:17:00.346486+00:00
-- url     : https://prove2.me/submissions/6d5b4269-dafd-44f7-a6e0-12a0c0bba3de

import Mathlib
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_62.hex_cf.Def_MultiunitProphetEVT_DPValue

namespace MultiunitProphetEVT
end MultiunitProphetEVT

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Set

/-- Tail-integral identity `E[(X - c)⁺] = ∫_c^∞ F̄`. -/
private lemma posPart_integral_eq_tail (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmean : Integrable (fun x : ℝ => x) μ) (c : ℝ) :
    ∫ x, max (x - c) 0 ∂μ = ∫ u in Ioi c, tailF μ u := by
  have hint : Integrable (fun x : ℝ => max (x - c) 0) μ :=
    (hmean.sub (integrable_const c)).pos_part
  rw [hint.integral_eq_integral_meas_lt (Filter.Eventually.of_forall fun x => le_max_right _ _)]
  have hset : ∀ t : ℝ, 0 < t → {a : ℝ | t < max (a - c) 0} = Ioi (t + c) := by
    intro t ht
    ext a
    simp only [mem_ofPred_eq, mem_Ioi]
    constructor
    · intro h
      rcases le_total (a - c) 0 with h' | h'
      · rw [max_eq_right h'] at h; linarith
      · rw [max_eq_left h'] at h; linarith
    · intro h
      rw [max_eq_left (by linarith)]; linarith
  have h1 : ∫ t in Ioi (0 : ℝ), μ.real {a : ℝ | t < max (a - c) 0} =
      ∫ t in Ioi (0 : ℝ), tailF μ (t + c) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    rw [hset t ht, tailF, cdf_eq_real, ← compl_Iic, measureReal_compl measurableSet_Iic,
      probReal_univ]
  rw [h1]
  have h2 := (measurePreserving_add_right (volume : Measure ℝ) c).setIntegral_preimage_emb
    (measurableEmbedding_addRight c) (fun u => tailF μ u) (Ioi c)
  have h3 : (fun x : ℝ => x + c) ⁻¹' Ioi c = Ioi 0 := by
    ext x; simp
  rw [h3] at h2
  exact h2

/-- The objective of the DP, rewritten. -/
private lemma objective_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmean : Integrable (fun x : ℝ => x) μ) (A B τ : ℝ) :
    (∫ x in Ici τ, x ∂μ) + A * μ.real (Ici τ) + B * μ.real (Iio τ) =
      B + ∫ x in Ici τ, (x - (B - A)) ∂μ := by
  have hc : μ.real (Iio τ) = 1 - μ.real (Ici τ) := by
    rw [← compl_Ici, measureReal_compl measurableSet_Ici, probReal_univ]
  rw [integral_sub hmean.integrableOn (integrable_const _).integrableOn, setIntegral_const, hc,
    smul_eq_mul]
  ring

/-- The supremum in the DP equation. -/
private lemma sup_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) μ) (A B : ℝ) :
    (⨆ τ : Ici (0 : ℝ),
        ((∫ x in Ici (τ : ℝ), x ∂μ) + A * μ.real (Ici (τ : ℝ)) + B * μ.real (Iio (τ : ℝ)))) =
      B + ∫ u in Ioi (B - A), tailF μ u := by
  set c := B - A with hcdef
  have hint : Integrable (fun x : ℝ => x - c) μ := hmean.sub (integrable_const c)
  have hpos : Integrable (fun x : ℝ => max (x - c) 0) μ := hint.pos_part
  have hle : ∀ τ : ℝ, ∫ x in Ici τ, (x - c) ∂μ ≤ ∫ x, max (x - c) 0 ∂μ := by
    intro τ
    calc ∫ x in Ici τ, (x - c) ∂μ ≤ ∫ x in Ici τ, max (x - c) 0 ∂μ :=
          setIntegral_mono hint.integrableOn hpos.integrableOn (fun x => le_max_left _ _)
      _ ≤ ∫ x, max (x - c) 0 ∂μ :=
          setIntegral_le_integral hpos (Filter.Eventually.of_forall fun x => le_max_right _ _)
  have hae : ∀ᵐ x ∂μ, 0 ≤ x := by
    rw [ae_iff]
    have : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext; simp
    rw [this]; exact hμ
  have hatt : ∫ x in Ici (max c 0), (x - c) ∂μ = ∫ x, max (x - c) 0 ∂μ := by
    rw [← integral_indicator measurableSet_Ici]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    by_cases h : x ∈ Ici (max c 0)
    · rw [indicator_of_mem h]
      have : c ≤ x := le_trans (le_max_left _ _) h
      rw [max_eq_left (by linarith)]
    · rw [indicator_of_notMem h]
      simp only [mem_Ici, not_le] at h
      have hc : max c 0 = c := by
        rcases le_total c 0 with h' | h'
        · rw [max_eq_right h'] at h; linarith
        · exact max_eq_left h'
      rw [hc] at h
      rw [max_eq_right (by linarith)]
  have hobj : ∀ τ : Ici (0 : ℝ),
      ((∫ x in Ici (τ : ℝ), x ∂μ) + A * μ.real (Ici (τ : ℝ)) + B * μ.real (Iio (τ : ℝ))) =
        B + ∫ x in Ici (τ : ℝ), (x - c) ∂μ := fun τ => objective_eq μ hmean A B τ
  simp_rw [hobj]
  rw [← posPart_integral_eq_tail μ hmean c]
  apply le_antisymm
  · exact ciSup_le fun τ => by linarith [hle τ]
  · refine le_ciSup_of_le ?_ ⟨max c 0, (le_max_right c 0 : (0:ℝ) ≤ max c 0)⟩ ?_
    · refine ⟨B + ∫ x, max (x - c) 0 ∂μ, ?_⟩
      rintro _ ⟨τ, rfl⟩
      simp only
      linarith [hle τ]
    · simp only
      rw [hatt]

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) μ) (n k : ℕ) (hn : 1 < n) (hk : 1 ≤ k) :
    dpVal μ n k = dpVal μ (n - 1) k +
      ∫ u in Ioi (dpVal μ (n - 1) k - dpVal μ (n - 1) (k - 1)), tailF μ u := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [dpVal]
  exact sup_eq μ hμ hmean (dpVal μ t j) (dpVal μ t (j + 1))
