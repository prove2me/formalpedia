-- Prove2me | solution 1 for BlockchainNV.optimal_order_traditional
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T22:47:25.414924+00:00
-- url     : https://prove2.me/submissions/2a21f03c-9629-4575-b029-1ad744279a0b

import Mathlib
import Definitions.hex_7c.hex_7a.Def_BlockchainNV_Params
import Definitions.hex_55.hex_f3.Def_BlockchainNV_IsModel
import Definitions.hex_4f.hex_de.Def_BlockchainNV_tradExpProfit
open MeasureTheory ProbabilityTheory Filter Set

namespace BlockchainNV

/-- Newsvendor gap: `(q − q*)·1{d > q*} − (min{q,d} − min{q*,d}) ≥ 0`. -/
noncomputable def nvGap (qs q d : ℝ) : ℝ :=
  (q - qs) * (Ioi qs).indicator (fun _ => (1 : ℝ)) d - (min q d - min qs d)

lemma nvGap_nonneg (qs q d : ℝ) : 0 ≤ nvGap qs q d := by
  unfold nvGap
  by_cases hd : d ∈ Ioi qs
  · simp only [indicator_of_mem hd, mul_one]
    simp only [mem_Ioi] at hd
    rw [min_eq_left hd.le]
    rcases le_total q d with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  · simp only [indicator_of_notMem hd, mul_zero, zero_sub]
    simp only [mem_Ioi, not_lt] at hd
    rw [min_eq_right hd]
    rcases le_total q d with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith

lemma nvGap_pos {qs q d : ℝ} (hd : d ∈ Ioo (min q qs) (max q qs)) : 0 < nvGap qs q d := by
  unfold nvGap
  obtain ⟨h1, h2⟩ := hd
  rcases le_total q qs with h | h
  · rw [min_eq_left h] at h1
    rw [max_eq_right h] at h2
    have : d ∉ Ioi qs := by simp [h2.le]
    simp only [indicator_of_notMem this, mul_zero, zero_sub, min_eq_right h2.le,
      min_eq_left h1.le]
    linarith
  · rw [min_eq_right h] at h1
    rw [max_eq_left h] at h2
    have : d ∈ Ioi qs := h1
    simp only [indicator_of_mem this, mul_one, min_eq_right h2.le, min_eq_left h1.le]
    linarith

lemma profit_sub_eq (p w s qs q d : ℝ) :
    profit p w s q d =
      profit p w s qs d + ((p - s) * (q - qs) * (Ioi qs).indicator (fun _ => (1 : ℝ)) d -
        (w - s) * (q - qs) - (p - s) * nvGap qs q d) := by
  unfold profit nvGap
  have hq : max (q - d) 0 = q - min q d := by
    rcases le_total q d with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]
  have hqs : max (qs - d) 0 = qs - min qs d := by
    rcases le_total qs d with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]
  rw [hq, hqs]; ring

/-- The newsvendor problem for any demand law `μ` on `ℝ` that charges every open interval:
the critical-ratio quantile `q*` (with `F(q*) = (p − w)/(p − s)`) is the unique solution of
`F(t) = (p − w)/(p − s)`, maximizes `q ↦ E[profit q D]`, and is its unique maximizer. -/
theorem newsvendor_optimal (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun d : ℝ => d) μ) (hpos : ∀ a b : ℝ, a < b → 0 < μ (Ioo a b))
    {p w s qs : ℝ} (hwp : w < p) (hsw : s < w) (hF : cdf μ qs = (p - w) / (p - s)) :
    (∀ t : ℝ, cdf μ t = (p - w) / (p - s) → t = qs) ∧
    (∀ q : ℝ, ∫ d, profit p w s q d ∂μ ≤ ∫ d, profit p w s qs d ∂μ) ∧
    (∀ q : ℝ, ∫ d, profit p w s q d ∂μ = ∫ d, profit p w s qs d ∂μ → q = qs) := by
  have hps : 0 < p - s := by linarith
  -- uniqueness of the quantile
  have hIoc : ∀ a b : ℝ, a < b → cdf μ a ≠ cdf μ b := by
    intro a b hab heq
    have h1 : μ (Ioc a b) = ENNReal.ofReal (cdf μ b - cdf μ a) := by
      have := (cdf μ).measure_Ioc a b
      rwa [measure_cdf] at this
    rw [heq, sub_self, ENNReal.ofReal_zero] at h1
    have := (hpos a b hab).trans_le (measure_mono Ioo_subset_Ioc_self)
    rw [h1] at this
    exact lt_irrefl _ this
  have huniq : ∀ t : ℝ, cdf μ t = (p - w) / (p - s) → t = qs := by
    intro t ht
    rcases lt_trichotomy t qs with h | h | h
    · exact absurd (ht.trans hF.symm) (hIoc _ _ h)
    · exact h
    · exact absurd (hF.trans ht.symm) (hIoc _ _ h)
  -- integrability
  have hmin : ∀ q : ℝ, Integrable (fun d => min q d) μ := fun q => (integrable_const q).inf hint
  have hind : Integrable (fun d => (Ioi qs).indicator (fun _ => (1 : ℝ)) d) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  have hgap : ∀ q : ℝ, Integrable (nvGap qs q) μ := fun q =>
    (hind.const_mul (q - qs)).sub ((hmin q).sub (hmin qs))
  have hprof : ∀ q : ℝ, Integrable (fun d => profit p w s q d) μ := by
    intro q
    unfold profit
    have : (fun d => p * min q d + s * max (q - d) 0 - w * q) =
        fun d => (p - s) * min q d + (s - w) * q := by
      funext d
      rcases le_total q d with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left (by linarith)]; ring
    rw [this]
    exact ((hmin q).const_mul _).add (integrable_const _)
  -- `E[profit q] = E[profit q*] − (p − s) E[gap]`
  have hInd : ∫ d, (Ioi qs).indicator (fun _ => (1 : ℝ)) d ∂μ = 1 - (p - w) / (p - s) := by
    rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one, ← compl_Iic,
      measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real, hF]
  have hkey : ∀ q : ℝ, ∫ d, profit p w s q d ∂μ =
      ∫ d, profit p w s qs d ∂μ - (p - s) * ∫ d, nvGap qs q d ∂μ := by
    intro q
    rw [integral_congr_ae (ae_of_all _ fun d => profit_sub_eq p w s qs q d),
      integral_add (hprof qs), integral_sub, integral_sub, integral_const_mul,
      integral_const_mul, hInd, integral_const, integral_const_mul]
    · simp only [probReal_univ, smul_eq_mul, one_mul]
      have : (p - s) * (1 - (p - w) / (p - s)) = w - s := by field_simp; ring
      linear_combination (q - qs) * this
    · exact hind.const_mul _
    · exact integrable_const _
    · exact (hind.const_mul _).sub (integrable_const _)
    · exact (hgap q).const_mul _
    · exact ((hind.const_mul _).sub (integrable_const _)).sub ((hgap q).const_mul _)
  have hg0 : ∀ q : ℝ, 0 ≤ ∫ d, nvGap qs q d ∂μ := fun q =>
    integral_nonneg fun d => nvGap_nonneg qs q d
  refine ⟨huniq, fun q => ?_, fun q hq => ?_⟩
  · rw [hkey q]
    nlinarith [hg0 q]
  · rw [hkey q] at hq
    have h0 : ∫ d, nvGap qs q d ∂μ = 0 := by
      have : (p - s) * ∫ d, nvGap qs q d ∂μ = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    by_contra hne
    have hae := (integral_eq_zero_iff_of_nonneg (fun d => nvGap_nonneg qs q d) (hgap q)).mp h0
    have hnull : μ {d | nvGap qs q d ≠ 0} = 0 := by
      rw [← ae_iff]; exact hae
    have hlt : min q qs < max q qs := min_lt_max.mpr hne
    have := hpos _ _ hlt
    rw [measure_mono_null (fun d hd => (nvGap_pos hd).ne') hnull] at this
    exact lt_irrefl _ this

/-- `F(t) = Φ((t − μ)/σ)` for the law `N(μ, σ²)`. -/
lemma cdf_gaussianReal_sq {μ σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    cdf (gaussianReal μ (σ ^ 2).toNNReal) t = cdf (gaussianReal 0 1) ((t - μ) / σ) := by
  have hmap : (gaussianReal 0 1).map (fun u => σ * u + μ) = gaussianReal μ (σ ^ 2).toNNReal := by
    rw [show (fun u => σ * u + μ) = (· + μ) ∘ (σ * ·) from rfl,
      ← Measure.map_map (measurable_add_const μ) (measurable_const_mul σ),
      gaussianReal_map_const_mul, gaussianReal_map_add_const]
    congr 1
    · ring
    · ext; simp [sq_nonneg]
  have hpre : (fun u => σ * u + μ) ⁻¹' Iic t = Iic ((t - μ) / σ) := by
    ext u
    simp only [mem_preimage, mem_Iic]
    rw [le_div_iff₀ hσ]
    constructor <;> intro h <;> linarith
  rw [cdf_eq_real, cdf_eq_real, ← hpre, ← map_measureReal_apply (by fun_prop) measurableSet_Iic,
    hmap]

lemma gaussianReal_Ioo_pos (μ : ℝ) {v : NNReal} (hv : v ≠ 0) {a b : ℝ} (hab : a < b) :
    0 < gaussianReal μ v (Ioo a b) := by
  refine pos_iff_ne_zero.mpr fun h => ?_
  have := gaussianReal_absolutelyContinuous' μ hv h
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
  linarith


/-- `D = λ + βX + ε ∼ N(λ + βµ_X, σ_D²)` with `σ_D = √(β²σ_X² + σ²)`. -/
lemma demand_hasLaw (θ : Params) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ε : Ω → ℝ} (hM : IsModel θ P X ε) :
    HasLaw (fun ω => θ.lam + θ.beta * X ω + ε ω)
      (gaussianReal (θ.lam + θ.beta * θ.muX)
        (Real.sqrt (θ.beta ^ 2 * θ.sigmaX ^ 2 + θ.sigma ^ 2) ^ 2).toNNReal) P := by
  obtain ⟨hX, hε, hind⟩ := hM
  have haff : HasLaw (fun x : ℝ => θ.lam + θ.beta * x)
      (gaussianReal (θ.lam + θ.beta * θ.muX)
        ((NNReal.mk (θ.beta ^ 2) (sq_nonneg _)) * (θ.sigmaX ^ 2).toNNReal))
      (gaussianReal θ.muX (θ.sigmaX ^ 2).toNNReal) := by
    refine ⟨by fun_prop, ?_⟩
    rw [show (fun x : ℝ => θ.lam + θ.beta * x) = (θ.lam + ·) ∘ (θ.beta * ·) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add, add_comm]
  have hY := haff.fun_comp hX
  have hsum := IndepFun.hasLaw_fun_add hY hε
    (hind.comp (measurable_const.add (measurable_const.mul measurable_id)) measurable_id)
  rw [gaussianReal_conv_gaussianReal, add_zero] at hsum
  convert hsum using 2
  apply NNReal.eq
  rw [Real.sq_sqrt (by positivity)]
  rw [Real.coe_toNNReal _ (by positivity)]
  simp [Real.coe_toNNReal _ (sq_nonneg _)]

end BlockchainNV

open BlockchainNV in
theorem solution (θ : Params) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ε : Ω → ℝ} (hM : IsModel θ P X ε) (z : ℝ)
    (hz : cdf (gaussianReal 0 1) z = (θ.p - θ.w) / (θ.p - θ.s)) :
    let σD : ℝ := Real.sqrt (θ.beta ^ 2 * θ.sigmaX ^ 2 + θ.sigma ^ 2)
    (cdf (P.map fun ω => θ.lam + θ.beta * X ω + ε ω) (θ.lam + θ.beta * θ.muX + σD * z) =
        (θ.p - θ.w) / (θ.p - θ.s) ∧
      ∀ t : ℝ, cdf (P.map fun ω => θ.lam + θ.beta * X ω + ε ω) t = (θ.p - θ.w) / (θ.p - θ.s) →
        t = θ.lam + θ.beta * θ.muX + σD * z) ∧
    (∀ q : ℝ, tradExpProfit θ P X ε q ≤ tradExpProfit θ P X ε (θ.lam + θ.beta * θ.muX + σD * z)) ∧
    (∀ q : ℝ, tradExpProfit θ P X ε q = tradExpProfit θ P X ε (θ.lam + θ.beta * θ.muX + σD * z) →
        q = θ.lam + θ.beta * θ.muX + σD * z) := by
  intro σD
  set a := θ.lam + θ.beta * θ.muX
  have hσD : 0 < σD := Real.sqrt_pos.2 (by have := θ.sigma_pos; positivity)
  have hv : (σD ^ 2).toNNReal ≠ 0 := by simp [Real.toNNReal_eq_zero, hσD.ne']
  have hD : HasLaw (fun ω => θ.lam + θ.beta * X ω + ε ω)
      (gaussianReal a (σD ^ 2).toNNReal) P := demand_hasLaw θ hM
  have hmap : P.map (fun ω => θ.lam + θ.beta * X ω + ε ω) =
      gaussianReal a (σD ^ 2).toNNReal := hD.map_eq
  have hF : cdf (gaussianReal a (σD ^ 2).toNNReal) (a + σD * z) =
      (θ.p - θ.w) / (θ.p - θ.s) := by
    rw [cdf_gaussianReal_sq hσD, show (a + σD * z - a) / σD = z by field_simp; ring, hz]
  have hint : Integrable (fun d : ℝ => d) (gaussianReal a (σD ^ 2).toNNReal) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  obtain ⟨huniq, hle, heq⟩ := newsvendor_optimal _ hint
    (fun _ _ h => gaussianReal_Ioo_pos a hv h) θ.w_lt_p θ.s_lt_w hF
  have hE : ∀ q : ℝ, tradExpProfit θ P X ε q =
      ∫ d, profit θ.p θ.w θ.s q d ∂gaussianReal a (σD ^ 2).toNNReal := by
    intro q
    have hm : Measurable (fun d => profit θ.p θ.w θ.s q d) := by unfold profit; fun_prop
    have h := hD.integral_comp (f := fun d => profit θ.p θ.w θ.s q d) hm.aestronglyMeasurable
    simp only [Function.comp_def] at h
    exact h
  rw [hmap]
  refine ⟨⟨hF, huniq⟩, fun q => ?_, fun q hq => heq q ?_⟩
  · rw [hE, hE]; exact hle q
  · rw [hE, hE] at hq; exact hq
