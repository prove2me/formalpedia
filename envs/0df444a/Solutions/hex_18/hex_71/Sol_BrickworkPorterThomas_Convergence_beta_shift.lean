-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.beta_shift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:07:08.033269+00:00
-- url     : https://prove2.me/submissions/8ba24d78-1f48-4d8b-a94f-6a4a502df85a

import Mathlib
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist
open MeasureTheory ProbabilityTheory Set
namespace BPT_F2B
lemma tv_le {μ ν : Measure ℝ} (c : ℝ)
    (h : ∀ s, MeasurableSet s → |(μ s).toReal - (ν s).toReal| ≤ c) :
    FoundationsRL.DECLower.tvDist μ ν ≤ c := by
  unfold FoundationsRL.DECLower.tvDist
  have : Nonempty {s : Set ℝ // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  exact ciSup_le fun s => h s.1 s.2
lemma abs_le_of_le_add (X Y : Measure ℝ) [IsProbabilityMeasure X] [IsProbabilityMeasure Y]
    (c : ℝ) (hc : 0 ≤ c) (h : ∀ E, MeasurableSet E → X E ≤ Y E + ENNReal.ofReal c)
    (E : Set ℝ) (hE : MeasurableSet E) : |(X E).toReal - (Y E).toReal| ≤ c := by
  have key : ∀ F, MeasurableSet F → (X F).toReal ≤ (Y F).toReal + c := by
    intro F hF
    have h0 := ENNReal.toReal_mono (by finiteness) (h F hF)
    rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal hc] at h0
  have h1 := key E hE
  have h2 := key Eᶜ hE.compl
  rw [prob_compl_eq_one_sub hE, prob_compl_eq_one_sub hE,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top] at h2
  simp only [ENNReal.toReal_one] at h2
  rw [abs_le]; constructor <;> linarith
lemma beta_one (n : ℕ) (hn : 1 ≤ n) : beta 1 n = 1 / n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hG : Real.Gamma n ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  unfold beta
  rw [Real.Gamma_one, add_comm, Real.Gamma_add_one hn']
  field_simp
lemma pdf_eq (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    betaPDF 1 n x = ENNReal.ofReal (n * (1 - x) ^ ((n : ℝ) - 1)) := by
  rw [betaPDF_of_pos_lt_one h0 h1, beta_one n hn]
  congr 1
  simp
lemma pdf_pt (n : ℕ) (hn : 1 ≤ n) (b : ℝ) (hb : 0 ≤ b) (y : ℝ) :
    betaPDF 1 n y ≤ betaPDF 1 n (y - b) + (Ioc 0 b).indicator (fun _ => ENNReal.ofReal n) y := by
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rcases le_or_gt y 0 with hy | hy
  · rw [betaPDF_eq_zero_of_nonpos hy]; exact zero_le
  rcases le_or_gt 1 y with hy1 | hy1
  · rw [betaPDF_eq_zero_of_one_le hy1]; exact zero_le
  rcases le_or_gt y b with hyb | hyb
  · rw [indicator_of_mem (show y ∈ Ioc 0 b from ⟨hy, hyb⟩)]
    refine le_trans ?_ le_add_self
    rw [pdf_eq n hn y hy hy1]
    apply ENNReal.ofReal_le_ofReal
    have : (1 - y) ^ ((n : ℝ) - 1) ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hn1
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith
  · refine le_trans ?_ le_self_add
    rw [pdf_eq n hn y hy hy1, pdf_eq n hn (y - b) (by linarith) (by linarith)]
    apply ENNReal.ofReal_le_ofReal
    have : (1 - y) ^ ((n : ℝ) - 1) ≤ (1 - (y - b)) ^ ((n : ℝ) - 1) :=
      Real.rpow_le_rpow (by linarith) (by linarith) hn1
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith
lemma shift_repr (n : ℕ) (r s : ℝ) (hr : 0 < r) (E : Set ℝ) (hE : MeasurableSet E) :
    (((betaMeasure 1 n).map (r * ·)).map (· + s)) E =
      ∫⁻ x, {x : ℝ | r * x ∈ E}.indicator (fun x => betaPDF 1 n (x - s / r)) x := by
  have hm1 : Measurable fun x : ℝ => r * x := by fun_prop
  have hm2 : Measurable fun x : ℝ => x + s := by fun_prop
  rw [Measure.map_apply hm2 hE, Measure.map_apply hm1 (hE.preimage hm2), betaMeasure,
    withDensity_apply _ ((hE.preimage hm2).preimage hm1), ← lintegral_indicator
      ((hE.preimage hm2).preimage hm1)]
  symm; rw [← lintegral_add_right_eq_self _ (s / r)]
  congr 1; funext x
  have : r * (x + s / r) = r * x + s := by field_simp
  by_cases hx : r * x + s ∈ E
  · rw [indicator_of_mem (show x + s / r ∈ {x : ℝ | r * x ∈ E} by
        simp only [Set.mem_ofPred_eq, this]; exact hx),
      indicator_of_mem (show x ∈ (fun x => r * x) ⁻¹' ((fun x => x + s) ⁻¹' E) from hx)]
    simp
  · rw [indicator_of_notMem (show x + s / r ∉ {x : ℝ | r * x ∈ E} by
        simp only [Set.mem_ofPred_eq, this]; exact hx),
      indicator_of_notMem (show x ∉ (fun x => r * x) ⁻¹' ((fun x => x + s) ⁻¹' E) from hx)]
lemma plain_repr (n : ℕ) (r : ℝ) (E : Set ℝ) (hE : MeasurableSet E) :
    ((betaMeasure 1 n).map (r * ·)) E =
      ∫⁻ x, {x : ℝ | r * x ∈ E}.indicator (fun x => betaPDF 1 n x) x := by
  have hm1 : Measurable fun x : ℝ => r * x := by fun_prop
  rw [Measure.map_apply hm1 hE, betaMeasure, withDensity_apply _ (hE.preimage hm1),
    ← lintegral_indicator (hE.preimage hm1)]
  rfl
end BPT_F2B
open BPT_F2B in
theorem solution (D : ℕ) (hD : 2 ≤ D) (r : ℝ) (hr : 0 < r) (s : ℝ) :
    FoundationsRL.DECLower.tvDist
        ((ProbabilityTheory.betaMeasure 1 ((D - 1 : ℕ) : ℝ)).map (r * ·))
        (((ProbabilityTheory.betaMeasure 1 ((D - 1 : ℕ) : ℝ)).map (r * ·)).map (· + s)) ≤
      ((D - 1 : ℕ) : ℝ) * |s| / r := by
  set n : ℕ := D - 1 with hn_def
  have hn : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  haveI : IsProbabilityMeasure (betaMeasure 1 (n : ℝ)) := isProbabilityMeasureBeta one_pos hnpos
  have hm1 : Measurable fun x : ℝ => r * x := by fun_prop
  have hm2 : Measurable fun x : ℝ => x + s := by fun_prop
  haveI : IsProbabilityMeasure ((betaMeasure 1 (n : ℝ)).map (r * ·)) :=
    Measure.isProbabilityMeasure_map hm1.aemeasurable
  haveI : IsProbabilityMeasure (((betaMeasure 1 (n : ℝ)).map (r * ·)).map (· + s)) :=
    Measure.isProbabilityMeasure_map hm2.aemeasurable
  set a := s / r with ha
  have hc : 0 ≤ (n : ℝ) * |a| := by positivity
  have hfin : (n : ℝ) * |a| = (n : ℝ) * |s| / r := by
    rw [ha, abs_div, abs_of_pos hr]; ring
  rw [← hfin]
  apply tv_le
  intro E hE
  have hS : MeasurableSet {x : ℝ | r * x ∈ E} := hE.preimage hm1
  rcases le_or_gt 0 a with ha0 | ha0
  · apply abs_le_of_le_add _ _ _ hc _ E hE
    intro F hF
    have hSF : MeasurableSet {x : ℝ | r * x ∈ F} := hF.preimage hm1
    rw [plain_repr n r F hF, shift_repr n r s hr F hF, abs_of_nonneg ha0]
    calc ∫⁻ x, {x : ℝ | r * x ∈ F}.indicator (fun x => betaPDF 1 n x) x
        ≤ ∫⁻ x, ({x : ℝ | r * x ∈ F}.indicator (fun x => betaPDF 1 n (x - a)) x +
            (Ioc 0 a).indicator (fun _ => ENNReal.ofReal n) x) := by
          apply lintegral_mono; intro x; dsimp only
          by_cases hx : x ∈ {x : ℝ | r * x ∈ F}
          · rw [indicator_of_mem hx, indicator_of_mem hx]; exact pdf_pt n hn a ha0 x
          · rw [indicator_of_notMem hx]; exact zero_le
      _ = _ := by
          rw [lintegral_add_right _ (measurable_const.indicator measurableSet_Ioc),
            lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc, sub_zero,
            ← ENNReal.ofReal_mul hnpos.le]
  · rw [abs_sub_comm]
    apply abs_le_of_le_add _ _ _ hc _ E hE
    intro F hF
    rw [plain_repr n r F hF, shift_repr n r s hr F hF, abs_of_neg ha0]
    calc ∫⁻ x, {x : ℝ | r * x ∈ F}.indicator (fun x => betaPDF 1 n (x - a)) x
        ≤ ∫⁻ x, ({x : ℝ | r * x ∈ F}.indicator (fun x => betaPDF 1 n x) x +
            (Ioc a 0).indicator (fun _ => ENNReal.ofReal n) x) := by
          apply lintegral_mono; intro x; dsimp only
          by_cases hx : x ∈ {x : ℝ | r * x ∈ F}
          · rw [indicator_of_mem hx, indicator_of_mem hx]
            have h1 := pdf_pt n hn (-a) (by linarith) (x - a)
            have e1 : x - a - -a = x := by ring
            rw [e1] at h1
            refine h1.trans (le_of_eq ?_)
            congr 1
            by_cases hx2 : x ∈ Ioc a 0
            · rw [indicator_of_mem hx2, indicator_of_mem]
              exact ⟨by linarith [hx2.1], by linarith [hx2.2]⟩
            · rw [indicator_of_notMem hx2, indicator_of_notMem]
              intro h; exact hx2 ⟨by linarith [h.1], by linarith [h.2]⟩
          · rw [indicator_of_notMem hx]; exact zero_le
      _ = _ := by
          rw [lintegral_add_right _ (measurable_const.indicator measurableSet_Ioc),
            lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc, zero_sub,
            ← ENNReal.ofReal_mul hnpos.le]
