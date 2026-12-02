-- Prove2me | solution 1 for BOLDSelect.Balance.normal_pairwise_ldp_of_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:45:17.112233+00:00
-- url     : https://prove2.me/submissions/7d6ff185-1c3b-4b3d-9f2f-6dcabacab36a

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma g10_tail_upper (m : ℝ) (hm : 0 < m) (v : ℝ≥0) (hv : v ≠ 0) :
    (gaussianReal m v).real (Iio 0) ≤ Real.exp (-(m ^ 2 / (2 * v))) := by
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 (fun h => hv (by exact_mod_cast h.symm))
  have h1 : (gaussianReal m v).real (Iio 0) ≤ (gaussianReal m v).real {x | id x ≤ 0} :=
    measureReal_mono (fun x (hx : x < 0) => (show id x ≤ 0 from le_of_lt hx))
  have h2 := measure_le_le_exp_mul_mgf (μ := gaussianReal m v) (X := id) (t := -(m / v)) 0
    (by have := div_pos hm hv'; linarith) (integrable_exp_mul_gaussianReal _)
  rw [mgf_id_gaussianReal, mul_zero, Real.exp_zero, one_mul] at h2
  refine h1.trans (h2.trans (le_of_eq ?_))
  congr 1
  field_simp
  ring

lemma g10_tail_lower (m : ℝ) (hm : 0 < m) (v : ℝ≥0) (hv : v ≠ 0) :
    (√(2 * π))⁻¹ * Real.exp (-(m + √(v : ℝ)) ^ 2 / (2 * v)) ≤ (gaussianReal m v).real (Iio 0) := by
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 (fun h => hv (by exact_mod_cast h.symm))
  have hsv : 0 < √(v : ℝ) := Real.sqrt_pos.2 hv'
  set c : ℝ := (√(2 * π * v))⁻¹ * Real.exp (-(m + √(v : ℝ)) ^ 2 / (2 * v)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hpdf : ∀ x ∈ Ioo (-√(v : ℝ)) 0, ENNReal.ofReal c ≤ gaussianPDF m v x := by
    intro x hx
    rw [gaussianPDF, gaussianPDFReal_def]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.2
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 : 0 < m - x := by linarith [hx.2]
    have h2 : m - x < m + √(v : ℝ) := by linarith [hx.1]
    have : (x - m) ^ 2 ≤ (m + √(v : ℝ)) ^ 2 := by
      rw [show (x - m) ^ 2 = (m - x) ^ 2 by ring]
      exact pow_le_pow_left₀ h1.le h2.le 2
    linarith
  have hge : ENNReal.ofReal c * ENNReal.ofReal (√(v : ℝ)) ≤ gaussianReal m v (Iio 0) := by
    rw [gaussianReal_apply m hv]
    calc ENNReal.ofReal c * ENNReal.ofReal (√(v : ℝ))
        = ∫⁻ x in Ioo (-√(v : ℝ)) 0, ENNReal.ofReal c := by
          rw [setLIntegral_const, Real.volume_Ioo, zero_sub, neg_neg]
      _ ≤ ∫⁻ x in Ioo (-√(v : ℝ)) 0, gaussianPDF m v x := setLIntegral_mono
          (measurable_gaussianPDF m v) hpdf
      _ ≤ ∫⁻ x in Iio 0, gaussianPDF m v x :=
          lintegral_mono_set (fun x hx => hx.2)
  have hfin : gaussianReal m v (Iio 0) ≠ ⊤ := measure_ne_top _ _
  have := ENNReal.toReal_mono hfin hge
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0, ENNReal.toReal_ofReal hsv.le] at this
  refine le_trans (le_of_eq ?_) this
  rw [hc, Real.sqrt_mul (by positivity) (v : ℝ)]
  field_simp

/-- Law of a finite sum of independent Gaussian variables. -/
lemma g10_sum_law {ι Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ι → Ω → ℝ) (hY : iIndepFun Y P) (hm : ∀ i, Measurable (Y i)) (a : ι → ℝ)
    (v : ι → ℝ≥0) (hl : ∀ i, P.map (Y i) = gaussianReal (a i) (v i)) (s : Finset ι) :
    P.map (∑ i ∈ s, Y i) = gaussianReal (∑ i ∈ s, a i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, gaussianReal_zero_var]
    rw [show (0 : Ω → ℝ) = fun _ => (0 : ℝ) from rfl, Measure.map_const, measure_univ, one_smul]
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, Finset.sum_insert hb, add_comm (Y b),
      add_comm (a b), add_comm (v b)]
    exact gaussianReal_add_gaussianReal_of_indepFun
      (hY.indepFun_finsetSum_of_notMem hm hb) ih (hl b)

/-- The law of the difference of two independent normal sample means. -/
lemma g10_diff_law {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (s : Fin M → ℝ≥0) (μ : Fin M → ℝ)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => gaussianReal (μ x) (s x)) W)
    (x y : Fin M) (hxy : x ≠ y) (m₁ m₂ : ℕ) (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    P.map (fun ω => (∑ k ∈ Finset.range m₁, W x k ω) / m₁ -
        (∑ k ∈ Finset.range m₂, W y k ω) / m₂) =
      gaussianReal (μ x - μ y) (s x / m₁ + s y / m₂) := by
  have hm₁ : (m₁ : ℝ) ≠ 0 := by exact_mod_cast h₁.ne'
  have hm₂ : (m₂ : ℝ) ≠ 0 := by exact_mod_cast h₂.ne'
  set e₁ : ℕ ↪ Fin M × ℕ := Function.Embedding.sectR x ℕ with he₁
  set e₂ : ℕ ↪ Fin M × ℕ := Function.Embedding.sectR y ℕ with he₂
  set c : Fin M × ℕ → ℝ := fun p => if p.1 = x then 1 / m₁ else -(1 / m₂) with hc
  have hdisj : Disjoint ((Finset.range m₁).map e₁) ((Finset.range m₂).map e₂) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_map, he₁, he₂, Function.Embedding.sectR_apply] at hp1 hp2
    obtain ⟨a, -, rfl⟩ := hp1
    obtain ⟨b, -, hb⟩ := hp2
    exact hxy (Prod.mk.inj hb).1.symm
  set S := (Finset.range m₁).map e₁ ∪ (Finset.range m₂).map e₂ with hS
  set Y : Fin M × ℕ → Ω → ℝ := fun p ω => c p * W p.1 p.2 ω with hYdef
  have hYind : iIndepFun Y P := hW.indep.comp (fun p w => c p * w) (fun p => by fun_prop)
  have hYm : ∀ p, Measurable (Y p) := fun p => by have := hW.meas p.1 p.2; fun_prop
  have hYl : ∀ p, P.map (Y p) = gaussianReal (c p * μ p.1)
      ((c p ^ 2).toNNReal * s p.1) := by
    intro p
    have : Y p = (fun w => c p * w) ∘ W p.1 p.2 := rfl
    rw [this, ← Measure.map_map (by fun_prop) (hW.meas p.1 p.2), hW.law p.1 p.2,
      gaussianReal_map_const_mul (c p)]
    congr 2
    exact NNReal.eq (by simp [Real.coe_toNNReal _ (sq_nonneg (c p))])
  have hfun : (fun ω => (∑ k ∈ Finset.range m₁, W x k ω) / m₁ -
      (∑ k ∈ Finset.range m₂, W y k ω) / m₂) = ∑ p ∈ S, Y p := by
    funext ω
    rw [Finset.sum_apply, hS, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    simp only [hYdef, he₁, he₂, hc, Function.Embedding.sectR_apply, if_true, if_neg hxy.symm]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hfun, g10_sum_law P Y hYind hYm _ _ hYl S]
  congr 1
  · rw [hS, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    simp only [he₁, he₂, hc, Function.Embedding.sectR_apply, if_true, if_neg hxy.symm,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
    ring
  · apply NNReal.eq
    rw [NNReal.coe_sum]
    simp only [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _), NNReal.coe_add, NNReal.coe_div,
      NNReal.coe_natCast]
    rw [hS, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    simp only [he₁, he₂, hc, Function.Embedding.sectR_apply, if_true, if_neg hxy.symm,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (μ : Fin M → ℝ)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (x y : Fin M) (hxy : x ≠ y) (hμ : μ y < μ x)
    (m₁ m₂ : ℕ → ℕ) (α₁ α₂ : ℝ) (h₁ : 0 < α₁) (h₂ : 0 < α₂)
    (hm₁ : Tendsto (fun n : ℕ => (m₁ n : ℝ) / n) atTop (𝓝 α₁))
    (hm₂ : Tendsto (fun n : ℕ => (m₂ n : ℝ) / n) atTop (𝓝 α₂)) :
    Tendsto (fun n : ℕ => -Real.log (P.real {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / m₁ n <
        (∑ k ∈ Finset.range (m₂ n), W y k ω) / m₂ n}) / n) atTop
      (𝓝 ((μ x - μ y) ^ 2 / (2 * ((s x : ℝ) / α₁ + (s y : ℝ) / α₂)))) := by
  have hW' : ObsArray P (fun x => gaussianReal (μ x) (s x)) W := by
    simpa only [hFam] using hW
  have hsx : 0 < (s x : ℝ) := by have := hs x; positivity
  have hsy : 0 < (s y : ℝ) := by have := hs y; positivity
  set δ := μ x - μ y with hδ
  have hδ0 : 0 < δ := by simp only [hδ]; linarith
  set v := (s x : ℝ) / α₁ + (s y : ℝ) / α₂ with hv
  have hv0 : 0 < v := by positivity
  -- `w n = n (s_x/m₁ + s_y/m₂) → v`
  set w : ℕ → ℝ := fun n => (s x : ℝ) / ((m₁ n : ℝ) / n) + (s y : ℝ) / ((m₂ n : ℝ) / n) with hw
  have hwlim : Tendsto w atTop (𝓝 v) :=
    (tendsto_const_nhds.div hm₁ h₁.ne').add (tendsto_const_nhds.div hm₂ h₂.ne')
  have hpos₁ : ∀ᶠ n : ℕ in atTop, 0 < (m₁ n : ℝ) / n := hm₁.eventually (lt_mem_nhds h₁)
  have hpos₂ : ∀ᶠ n : ℕ in atTop, 0 < (m₂ n : ℝ) / n := hm₂.eventually (lt_mem_nhds h₂)
  set K : ℝ := Real.log (√(2 * π)) + 1 / 2 with hK
  have hlow : Tendsto (fun n : ℕ => δ ^ 2 / (2 * w n)) atTop (𝓝 (δ ^ 2 / (2 * v))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.mul hwlim) (by positivity)
  have hup : Tendsto (fun n : ℕ => δ ^ 2 / (2 * w n) + K / n + δ / (√(w n) * √(n : ℝ))) atTop
      (𝓝 (δ ^ 2 / (2 * v))) := by
    have h1 : Tendsto (fun n : ℕ => K / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat K
    have hsw : Tendsto (fun n : ℕ => √(w n)) atTop (𝓝 √v) :=
      (Real.continuous_sqrt.tendsto v).comp hwlim
    have hsq : Tendsto (fun n : ℕ => √(w n) * √(n : ℝ)) atTop atTop := by
      have := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_pos
        (Real.sqrt_pos.2 hv0) hsw
      refine this.congr fun n => ?_
      simp only [Function.comp, Pi.mul_apply]
      ring
    have h2 : Tendsto (fun n : ℕ => δ / (√(w n) * √(n : ℝ))) atTop (𝓝 0) :=
      hsq.const_div_atTop δ
    simpa using (hlow.add h1).add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  all_goals
    filter_upwards [hpos₁, hpos₂, eventually_ge_atTop 1] with n a1 a2 hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hm₁0 : 0 < m₁ n := by
      have : (0 : ℝ) < m₁ n := by
        rcases (div_pos_iff.1 a1) with h | h
        · exact h.1
        · exact absurd h.2 (not_lt.2 hn'.le)
      exact_mod_cast this
    have hm₂0 : 0 < m₂ n := by
      have : (0 : ℝ) < m₂ n := by
        rcases (div_pos_iff.1 a2) with h | h
        · exact h.1
        · exact absurd h.2 (not_lt.2 hn'.le)
      exact_mod_cast this
    have hm₁r : (0 : ℝ) < m₁ n := by exact_mod_cast hm₁0
    have hm₂r : (0 : ℝ) < m₂ n := by exact_mod_cast hm₂0
    set V : ℝ≥0 := s x / (m₁ n : ℝ≥0) + s y / (m₂ n : ℝ≥0) with hV
    have hVr : (V : ℝ) = w n / n := by
      simp only [hV, hw]; push_cast; field_simp
    have hwn : 0 < w n := by simp only [hw]; positivity
    have hV0 : V ≠ 0 := by
      intro h
      have : (V : ℝ) = 0 := by rw [h]; rfl
      rw [hVr] at this
      exact absurd this (by positivity)
    have hlaw := g10_diff_law P s μ W hW' x y hxy (m₁ n) (m₂ n) hm₁0 hm₂0
    have hP : P.real {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / m₁ n <
        (∑ k ∈ Finset.range (m₂ n), W y k ω) / m₂ n} = (gaussianReal δ V).real (Iio 0) := by
      have hmeas : Measurable (fun ω => (∑ k ∈ Finset.range (m₁ n), W x k ω) / m₁ n -
          (∑ k ∈ Finset.range (m₂ n), W y k ω) / m₂ n) := by
        have := hW.meas; fun_prop
      rw [measureReal_def, measureReal_def, ← hlaw, Measure.map_apply hmeas measurableSet_Iio]
      congr 2
      ext ω
      simp only [mem_setOf_eq, mem_preimage, mem_Iio, sub_neg]
    rw [hP]
  · -- lower envelope
    have hupp := g10_tail_upper δ hδ0 V hV0
    have hpp : 0 < (gaussianReal δ V).real (Iio 0) :=
      lt_of_lt_of_le (by positivity) (g10_tail_lower δ hδ0 V hV0)
    have hl := Real.log_le_log hpp hupp
    rw [Real.log_exp, hVr] at hl
    rw [le_div_iff₀ hn']
    have : δ ^ 2 / (2 * (w n / n)) = δ ^ 2 / (2 * w n) * n := by field_simp
    linarith
  · -- upper envelope
    have hlo := g10_tail_lower δ hδ0 V hV0
    have hpos : 0 < (√(2 * π))⁻¹ * Real.exp (-(δ + √(V : ℝ)) ^ 2 / (2 * (V : ℝ))) := by
      positivity
    have hl := Real.log_le_log hpos hlo
    rw [Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_exp] at hl
    set r := √(V : ℝ) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 (by rw [hVr]; positivity)
    have hr2 : r ^ 2 = (V : ℝ) := Real.sq_sqrt (by rw [hVr]; positivity)
    have hrw : r = √(w n) / √(n : ℝ) := by rw [hr, hVr, Real.sqrt_div' _ hn'.le]
    have hsqw : 0 < √(w n) := Real.sqrt_pos.2 hwn
    have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
    have hsq_n : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
    have e1 : -(δ + r) ^ 2 / (2 * (V : ℝ)) = -(δ ^ 2 / (2 * (V : ℝ)) + δ / r + 1 / 2) := by
      rw [← hr2]; field_simp; ring
    have e2 : δ ^ 2 / (2 * (V : ℝ)) = n * (δ ^ 2 / (2 * w n)) := by
      rw [hVr]; field_simp
    have e3 : δ / r = n * (δ / (√(w n) * √(n : ℝ))) := by
      rw [hrw]
      have hnn : (n : ℝ) = √(n : ℝ) * √(n : ℝ) := (Real.mul_self_sqrt hn'.le).symm
      calc δ / (√(w n) / √(n : ℝ)) = δ * √(n : ℝ) / √(w n) := by field_simp
        _ = (√(n : ℝ) * √(n : ℝ)) * (δ / (√(w n) * √(n : ℝ))) := by field_simp
        _ = n * (δ / (√(w n) * √(n : ℝ))) := by rw [← hnn]
    rw [e1, e2, e3] at hl
    rw [div_le_iff₀ hn']
    have e4 : (δ ^ 2 / (2 * w n) + K / n + δ / (√(w n) * √(n : ℝ))) * n =
        n * (δ ^ 2 / (2 * w n)) + K + n * (δ / (√(w n) * √(n : ℝ))) := by
      field_simp
    rw [e4, hK]
    linarith


