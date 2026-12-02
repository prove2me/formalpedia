-- Prove2me | solution 1 for GMCPBandit.Regret.random_sample_size_chernoff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:29:28.806838+00:00
-- url     : https://prove2.me/submissions/baa50a82-2297-41e8-9d71-9abafc3555dc

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm
import Theorems.hex_52.hex_58.Thm_GMCPBandit_Regret_indep_unit_sum_tails

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

private lemma sz_prob_explore {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (P : Measure Ω)
    (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K) (hVA : IsExplorationCoins P V A) (k : Fin K) (t : ℕ)
    (ht : 1 ≤ t) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    P (V t ⁻¹' Set.Iic c ∩ A t ⁻¹' {k}) = ENNReal.ofReal c * (K : ENNReal)⁻¹ := by
  rw [(hVA.indep_V_A t ht).measure_inter_preimage_eq_mul _ _
    measurableSet_Iic (measurableSet_singleton k)]
  congr 1
  · rw [← Measure.map_apply (hVA.measurable_V t ht) measurableSet_Iic,
      hVA.law_V t ht, Measure.restrict_apply measurableSet_Iic]
    have : Set.Iic c ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 c := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hc1⟩
    rw [this, Real.volume_Icc, sub_zero]
  · exact hVA.law_A t ht k

private lemma sz_sum_range_eq_Icc (f : ℕ → ℝ) (T : ℕ) :
    ∑ j ∈ Finset.range T, f (j + 1) = ∑ t ∈ Finset.Icc 1 T, f t := by
  induction T with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} [NeZero K]
    (P : Measure Ω) [IsProbabilityMeasure P] (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hVA : IsExplorationCoins P V A) (t0 : ℝ) (ht0 : 0 ≤ t0) (k : Fin K) (T : ℕ) :
    P.real {ω | ((randomSet t0 (fun s => V s ω) (fun s => A s ω) k T).card : ℝ) ≤
        (∑ s ∈ Finset.Icc 1 T, min 1 (t0 / s) / K) / 2} ≤
      Real.exp (-((∑ s ∈ Finset.Icc 1 T, min 1 (t0 / s) / K) / 10)) := by
  classical
  set c : ℕ → ℝ := fun j => min 1 (t0 / ((j + 1 : ℕ) : ℝ)) with hc
  have hc0 : ∀ j, 0 ≤ c j := fun j => le_min zero_le_one (by positivity)
  have hc1 : ∀ j, c j ≤ 1 := fun j => min_le_left _ _
  set G : ℕ → ℝ × Fin K → ℝ := fun j p => if p.1 ≤ c j ∧ p.2 = k then 1 else 0 with hG
  have hGm : ∀ j, Measurable (G j) := by
    intro j
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_le measurable_fst measurable_const).inter
      (measurable_snd (measurableSet_singleton k))
  set Y : ℕ → Ω → ℝ := fun j ω => G j (V (j + 1) ω, A (j + 1) ω) with hY
  have hind : iIndepFun Y P := hVA.iIndep_time.comp G hGm
  have hYm : ∀ j, Measurable (Y j) := fun j =>
    (hGm j).comp ((hVA.measurable_V _ (by omega)).prodMk (hVA.measurable_A _ (by omega)))
  have h01 : ∀ j ω, 0 ≤ Y j ω ∧ Y j ω ≤ 1 := by
    intro j ω; simp only [hY, hG]; split_ifs <;> norm_num
  have hEY : ∀ j, ∫ ω, Y j ω ∂P = c j / K := by
    intro j
    have hset : Y j = (V (j + 1) ⁻¹' Set.Iic (c j) ∩ A (j + 1) ⁻¹' {k}).indicator 1 := by
      funext ω
      simp only [hY, hG, Set.indicator, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic,
        Set.mem_singleton_iff, Pi.one_apply]
    have hms : MeasurableSet (V (j + 1) ⁻¹' Set.Iic (c j) ∩ A (j + 1) ⁻¹' {k}) :=
      ((hVA.measurable_V _ (by omega)) measurableSet_Iic).inter
        ((hVA.measurable_A _ (by omega)) (measurableSet_singleton k))
    rw [hset, integral_indicator_one hms, measureReal_def,
      sz_prob_explore P V A hVA k (j + 1) (by omega) (c j) (hc0 j) (hc1 j),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (hc0 j), ENNReal.toReal_inv, ENNReal.toReal_natCast]
    ring
  have hsumE : ∑ j ∈ Finset.range T, ∫ ω, Y j ω ∂P = ∑ s ∈ Finset.Icc 1 T, min 1 (t0 / s) / K := by
    simp_rw [hEY, hc]
    exact sz_sum_range_eq_Icc (fun s => min 1 (t0 / (s : ℝ)) / K) T
  have hcard : ∀ ω, ((randomSet t0 (fun s => V s ω) (fun s => A s ω) k T).card : ℝ) =
      ∑ j ∈ Finset.range T, Y j ω := by
    intro ω
    unfold randomSet
    rw [Finset.card_filter, Nat.cast_sum]
    rw [← sz_sum_range_eq_Icc (fun s => ((if explore t0 (fun s => V s ω) s ∧ A s ω = k then 1 else 0 :
      ℕ) : ℝ)) T]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hY, hG, hc, explore]
    by_cases h : V (j + 1) ω ≤ min 1 (t0 / ((j + 1 : ℕ) : ℝ)) ∧ A (j + 1) ω = k
    · simp [h]
    · simp [h]
  have h := (indep_unit_sum_tails P Y hind hYm h01 (Finset.range T)).1
    (∑ s ∈ Finset.Icc 1 T, min 1 (t0 / s) / K) hsumE.ge
  simp_rw [hcard]
  exact h

