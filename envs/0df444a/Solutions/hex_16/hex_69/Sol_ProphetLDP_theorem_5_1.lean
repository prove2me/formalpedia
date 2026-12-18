-- Prove2me | solution 1 for ProphetLDP.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:12:28.336677+00:00
-- url     : https://prove2.me/submissions/519769c3-842f-4bda-ac51-1d7d8615df07

import Theorems.hex_52.hex_73.Thm_ProphetLDP_proposition_5_2
import Theorems.hex_2c.hex_a5.Thm_ProphetLDP_proposition_5_3

open MeasureTheory ProbabilityTheory Filter Topology ProphetLDP
open scoped NNReal ENNReal

private lemma finiteV {n : ℕ} {F : Fin n → Measure ℝ≥0} (hF : InClass F) : V F ≠ ∞ := by
  letI (i : Fin n) : IsProbabilityMeasure (F i) := (hF i).1
  have h : V F ≤ ∑ i, mean (F i) := by
    unfold V
    refine iSup_le fun τ => iSup_le fun _ => ?_
    calc
      _ ≤ ∫⁻ ω : Fin n → ℝ≥0, ∑ i, (ω i : ℝ≥0∞) ∂Measure.pi F := by
        apply lintegral_mono
        intro ω
        unfold stopped
        exact Finset.sum_le_sum fun i _ => by split_ifs <;> simp
      _ = _ := by
        rw [lintegral_finsetSum (f := fun (i : Fin n) (ω : Fin n → ℝ≥0) => (ω i : ℝ≥0∞)) Finset.univ (fun i _ => measurable_coe_nnreal_ennreal.comp (measurable_pi_apply i))]
        exact Finset.sum_congr rfl fun i _ => (measurePreserving_eval F i).lintegral_comp measurable_coe_nnreal_ennreal
  exact (lt_of_le_of_lt h (ENNReal.sum_lt_top.mpr fun i _ => ((hF i).2).lt_top)).ne

private lemma validXq (ε : ℝ) (n : ℕ) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    InClass (Xq ε n q) := by
  intro i
  unfold Xq
  split
  · exact ⟨inferInstance, by simp⟩
  · constructor
    · constructor
      simp [twoPoint, ← ENNReal.ofReal_add h0 (sub_nonneg.mpr h1)]
    · simp [twoPoint, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul,
        ENNReal.mul_ne_top]

theorem solution (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) (hn : 1 ≤ n) :
    ratioInf n (W ε) V = ENNReal.ofReal (Real.exp ε / ((n : ℝ) - 1 + Real.exp ε)) := by
  apply le_antisymm
  · have hlim := proposition_5_3 ε hε n hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hpos : 0 < ENNReal.ofReal (Real.exp ε / ((n : ℝ) - 1 + Real.exp ε)) := by
      apply ENNReal.ofReal_pos.mpr
      exact div_pos (Real.exp_pos _) (by linarith [Real.exp_pos ε])
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [self_mem_nhdsWithin, ((gt_mem_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds),
      hlim.eventually (lt_mem_nhds hpos), hlim.eventually (gt_mem_nhds ENNReal.ofReal_lt_top)] with q hq0 hq1 hqpos hqfin
    have hv : V (Xq ε n q) ≠ 0 := by
      intro h
      by_cases hw : W ε (Xq ε n q) = 0
      · simp [h, hw] at hqpos
      · simp [h, ENNReal.div_zero hw] at hqfin
    exact iInf_le_of_le (Xq ε n q) (iInf_le_of_le (validXq ε n (le_of_lt hq0) hq1.le) (iInf_le _ hv))
  · refine le_iInf fun F => le_iInf fun hF => le_iInf fun hv => ?_
    exact (ENNReal.le_div_iff_mul_le (.inl hv) (.inl (finiteV hF))).2 (proposition_5_2 ε hε n hn F hF)
