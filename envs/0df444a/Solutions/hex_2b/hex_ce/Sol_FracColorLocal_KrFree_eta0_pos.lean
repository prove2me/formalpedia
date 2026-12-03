-- Prove2me | solution 1 for FracColorLocal.KrFree.eta0_pos
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T22:13:12.826282+00:00
-- url     : https://prove2.me/submissions/2d42ee97-5089-4430-9fb6-a0b18749b587

import Mathlib
import Definitions.hex_8c.hex_b3.Def_FracColorLocal_KrFree_Shearer

open Filter Topology

namespace FracColorLocal.KrFree.Eta0Aux

lemma shearer_eq {x : ℝ} (hx : x ≠ 1) :
    shearerF x = (x * Real.log x - x + 1) / (x - 1) ^ 2 := by
  unfold shearerF
  split_ifs with h0
  · subst h0; simp
  · rfl

lemma key_bound {h : ℝ} (h0 : h ≠ 0) (h1 : |h| ≤ 1 / 2) :
    |((1 + h) * Real.log (1 + h) - (1 + h) + 1) / ((1 + h) - 1) ^ 2 - 1 / 2| ≤ 4 * |h| := by
  have hlt : |-h| < 1 := by rw [abs_neg]; linarith
  have hE := Real.abs_log_sub_add_sum_range_le hlt 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sub_neg_eq_add] at hE
  set E := Real.log (1 + h) - h + h ^ 2 / 2 with hEdef
  have hE' : |E| ≤ 2 * |h| ^ 3 := by
    have : (0 + (-h) ^ (0 + 1) / ((0 : ℕ) + 1 : ℝ) + (-h) ^ (1 + 1) / ((1 : ℕ) + 1 : ℝ)
        + Real.log (1 + h)) = E := by
      rw [hEdef]; push_cast; ring
    rw [this, abs_neg] at hE
    have hpos : 0 < 1 - |h| := by linarith
    calc |E| ≤ |h| ^ (2 + 1) / (1 - |h|) := hE
      _ ≤ 2 * |h| ^ 3 := by
        rw [div_le_iff₀ hpos]
        have : 0 ≤ |h| ^ 3 := by positivity
        rw [show (2:ℕ) + 1 = 3 from rfl]
        nlinarith [mul_nonneg this (by linarith : (0:ℝ) ≤ 1/2 - |h|)]
  have hh2 : 0 < h ^ 2 := by positivity
  have heq : ((1 + h) * Real.log (1 + h) - (1 + h) + 1) / ((1 + h) - 1) ^ 2 - 1 / 2
      = (-h ^ 3 / 2 + (1 + h) * E) / h ^ 2 := by
    rw [hEdef, add_sub_cancel_left]; field_simp; ring
  rw [heq, abs_div, abs_of_pos hh2, div_le_iff₀ hh2]
  have h1h : |1 + h| ≤ 3 / 2 := by
    calc |1 + h| ≤ |1| + |h| := abs_add_le _ _
      _ ≤ 3 / 2 := by norm_num; linarith
  have habs3 : |h| ^ 3 = |h ^ 3| := (abs_pow h 3).symm
  have hsq : h ^ 2 = |h| ^ 2 := (sq_abs h).symm
  calc |-h ^ 3 / 2 + (1 + h) * E| ≤ |-h ^ 3 / 2| + |(1 + h) * E| := abs_add_le _ _
    _ = |h| ^ 3 / 2 + |1 + h| * |E| := by
        rw [abs_mul, abs_div, abs_neg, ← habs3]; norm_num
    _ ≤ |h| ^ 3 / 2 + 3 / 2 * (2 * |h| ^ 3) := by
        gcongr
    _ ≤ 4 * |h| * h ^ 2 := by
        rw [hsq]; have : 0 ≤ |h| ^ 3 := by positivity
        nlinarith

lemma tendsto_at_one :
    Tendsto (fun x : ℝ => (x * Real.log x - x + 1) / (x - 1) ^ 2) (𝓝[≠] 1) (𝓝 (1 / 2)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min (1 / 2) (ε / 4), by positivity, ?_⟩
  intro x hx hdist
  rw [Real.dist_eq] at hdist ⊢
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have hb := key_bound (h := x - 1) hx1 (le_trans hdist.le (min_le_left _ _))
  simp only [add_sub_cancel] at hb
  calc _ ≤ 4 * |x - 1| := hb
    _ < 4 * (ε / 4) := by
        have := lt_of_lt_of_le hdist (min_le_right _ _); linarith
    _ = ε := by ring

lemma continuous_shearer : Continuous shearerF := by
  rw [continuous_iff_continuousAt]
  intro d
  by_cases hd : d = 1
  · subst hd
    rw [← continuousWithinAt_compl_self]
    have h12 : shearerF 1 = 1 / 2 := by unfold shearerF; norm_num
    rw [ContinuousWithinAt, h12]
    refine tendsto_at_one.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (shearer_eq hx).symm
  · have hc : ContinuousAt (fun x : ℝ => (x * Real.log x - x + 1) / (x - 1) ^ 2) d := by
      apply ContinuousAt.div
      · exact ((Real.continuous_mul_log.sub continuous_id).add continuous_const).continuousAt
      · fun_prop
      · exact pow_ne_zero _ (sub_ne_zero.mpr hd)
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hd] with x hx
    exact shearer_eq hx

lemma shearer_pos {d : ℝ} (hd : 0 ≤ d) : 0 < shearerF d := by
  by_cases h0 : d = 0
  · subst h0; unfold shearerF; norm_num
  by_cases h1 : d = 1
  · subst h1; unfold shearerF; norm_num
  rw [shearer_eq h1]
  have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm h0)
  apply div_pos _ (by positivity)
  have hl := Real.log_lt_sub_one_of_pos (inv_pos.mpr hdpos) (by
    intro h; exact h1 (inv_eq_one.mp h))
  rw [Real.log_inv] at hl
  have : d * (-Real.log d) < d * (d⁻¹ - 1) := mul_lt_mul_of_pos_left hl hdpos
  rw [mul_sub, mul_inv_cancel₀ (ne_of_gt hdpos)] at this
  nlinarith

lemma log_pos' {d : ℝ} (hd : 0 ≤ d) : 0 < Real.log (d + 2) := Real.log_pos (by linarith)

lemma tendsto_F :
    Tendsto (fun d : ℝ => (d + 1) * shearerF d / Real.log (d + 2)) atTop (𝓝 1) := by
  have hu : Tendsto (fun d : ℝ => d⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hv : Tendsto (fun d : ℝ => (Real.log (d + 2))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 2 tendsto_id)).inv_tendsto_atTop
  have hlog : Tendsto (fun d : ℝ => Real.log (1 + 2 * d⁻¹)) atTop (𝓝 0) := by
    have : Tendsto (fun d : ℝ => 1 + 2 * d⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hu.const_mul 2)
    have h' := (Real.continuousAt_log one_ne_zero).tendsto.comp this
    simpa [Function.comp_def] using h'
  have hlim : Tendsto (fun d : ℝ =>
      (1 + d⁻¹) / (1 - d⁻¹) ^ 2 * (1 - Real.log (1 + 2 * d⁻¹) * (Real.log (d + 2))⁻¹)
        - (1 + d⁻¹) / (1 - d⁻¹) * (Real.log (d + 2))⁻¹) atTop (𝓝 1) := by
    have h1 : Tendsto (fun d : ℝ => 1 + d⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hu
    have h2 : Tendsto (fun d : ℝ => 1 - d⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hu
    have := ((h1.div (h2.pow 2) (by norm_num)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hlog.mul hv))).sub
      ((h1.div h2 (by norm_num)).mul hv)
    simpa using this
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with d hd
  have hd0 : d ≠ 0 := by positivity
  have hd1 : d - 1 ≠ 0 := by linarith
  have hd1' : 1 - d⁻¹ ≠ 0 := by
    rw [sub_ne_zero]; intro h; rw [eq_comm, inv_eq_one] at h; linarith
  have hL : Real.log (d + 2) ≠ 0 := (log_pos' (by linarith)).ne'
  have hsplit : Real.log (1 + 2 * d⁻¹) = Real.log (d + 2) - Real.log d := by
    rw [← Real.log_div (by linarith) hd0]; congr 1; field_simp
  rw [shearer_eq (by linarith), hsplit]
  have e1 : 1 - d⁻¹ = (d - 1) / d := by field_simp
  have e2 : 1 + d⁻¹ = (d + 1) / d := by field_simp
  rw [e1, e2]
  field_simp
  ring

end FracColorLocal.KrFree.Eta0Aux

open FracColorLocal.KrFree FracColorLocal.KrFree.Eta0Aux in
theorem solution :
    ContinuousOn (fun d : ℝ => (d + 1) * shearerF d / Real.log (d + 2)) (Set.Ici 0) ∧
    (∀ d : ℝ, 0 ≤ d → 0 < (d + 1) * shearerF d / Real.log (d + 2)) ∧
    Tendsto (fun d : ℝ => (d + 1) * shearerF d / Real.log (d + 2)) atTop (𝓝 1) ∧
    0 < sInf ((fun d : ℝ => (d + 1) * shearerF d / Real.log (d + 2)) '' Set.Ici 0) := by
  set F := fun d : ℝ => (d + 1) * shearerF d / Real.log (d + 2) with hF
  have hcont : ContinuousOn F (Set.Ici 0) := by
    apply ContinuousOn.div
    · exact ((continuous_id.add continuous_const).mul continuous_shearer).continuousOn
    · apply ContinuousOn.log (by fun_prop)
      intro x hx; simp only [Set.mem_Ici] at hx; linarith
    · intro x hx; exact (log_pos' hx).ne'
  have hpos : ∀ d : ℝ, 0 ≤ d → 0 < F d := fun d hd =>
    div_pos (mul_pos (by linarith) (shearer_pos hd)) (log_pos' hd)
  have htend : Tendsto F atTop (𝓝 1) := tendsto_F
  refine ⟨hcont, hpos, htend, ?_⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htend.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)))
  set M' := max M 0
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M')).exists_isMinOn
    (Set.nonempty_Icc.mpr (le_max_right _ _))
    (hcont.mono (fun x hx => (Set.mem_Ici.mpr hx.1)))
  have hm : 0 < F x₀ := hpos x₀ hx₀.1
  have hlb : ∀ y ∈ F '' Set.Ici 0, min (F x₀) (1 / 2) ≤ y := by
    rintro y ⟨d, hd, rfl⟩
    simp only [Set.mem_Ici] at hd
    by_cases hdM : d ≤ M'
    · exact (min_le_left _ _).trans (hmin ⟨hd, hdM⟩)
    · exact (min_le_right _ _).trans (hM d (le_trans (le_max_left _ _) (le_of_not_ge hdM))).le
  calc (0 : ℝ) < min (F x₀) (1 / 2) := lt_min hm (by norm_num)
    _ ≤ sInf (F '' Set.Ici 0) := le_csInf ⟨F 0, 0, Set.mem_Ici.mpr le_rfl, rfl⟩ hlb
