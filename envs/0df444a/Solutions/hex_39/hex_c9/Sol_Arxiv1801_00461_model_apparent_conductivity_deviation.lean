-- Prove2me | solution 1 for Arxiv1801_00461.model_apparent_conductivity_deviation
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T22:23:27.333486+00:00
-- url     : https://prove2.me/submissions/26fc96ae-b180-4a9d-b7e8-9a9e7dfe5949

import Mathlib
import Definitions.hex_02.hex_70.Def_Arxiv1801_00461_Basic

open MeasureTheory Filter Topology Arxiv1801_00461

/-!
Proof of M12 (`Arxiv1801_00461.model_apparent_conductivity_deviation`):
1. Existence of the principal-value limit `lim_{δ → 0⁺} kernelTrunc x δ` for `-1 < x < 1`
   via the inversion `y = 1/t` folding `(1 + δ, 1/δ)` onto `(δ, 1/(1 + δ))`, canceling the
   pole at `t = 1` into the proper integral `∫₀¹ (t^x - t^{-x}) / (1 - t²) dt` plus an `O(δ)`
   boundary mismatch on `[1 - δ, 1/(1 + δ)]`.
2. Evaluation of `HasHilbert (omegaEpsDev eps0 kappa x) ω (kappaOne kappa x / ω ^ (1 + x))`
   for `ω > 0` by pairing `(-1/δ, -δ)` with `(δ, 1/δ)` via oddness of `omegaEpsDev`,
   rescaling `b = ω * y`, and bounding the `O(δ)` middle remainder around `ω` and the
   `O(δ^{1+x})` upper-cutoff mismatch between `ω/δ` and `1/(ω*δ)`.
-/

/-- The folded integrand `(t^x - t^{-x}) / (1 - t^2)` on `(0, 1)`. -/
private noncomputable def foldedKernel (x t : ℝ) : ℝ :=
  (t ^ x - t ^ (-x)) / (1 - t ^ 2)

/-- Near `t = 1`, `foldedKernel x t` tends to `-x`. -/
private lemma tendsto_foldedKernel_one (x : ℝ) :
    Tendsto (foldedKernel x) (𝓝[≠] (1 : ℝ)) (𝓝 (-x)) := by
  have hd1 : HasDerivAt (fun t : ℝ => t ^ x) (x * (1 : ℝ) ^ (x - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  have hd2 : HasDerivAt (fun t : ℝ => t ^ (-x)) ((-x) * (1 : ℝ) ^ (-x - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  have hsub : HasDerivAt (fun t : ℝ => t ^ x - t ^ (-x)) (2 * x) 1 := by
    have h := hd1.sub hd2
    simp only [Real.one_rpow, mul_one, sub_neg_eq_add] at h
    rw [show (2 : ℝ) * x = x + x by ring]
    exact h
  have hslope : Tendsto (slope (fun t : ℝ => t ^ x - t ^ (-x)) 1) (𝓝[≠] (1 : ℝ)) (𝓝 (2 * x)) :=
    hasDerivAt_iff_tendsto_slope.mp hsub
  have hden : Tendsto (fun t : ℝ => 1 + t) (𝓝[≠] (1 : ℝ)) (𝓝 2) := by
    have : Tendsto (fun t : ℝ => (1 : ℝ) + t) (𝓝 (1 : ℝ)) (𝓝 (1 + 1)) :=
      tendsto_const_nhds.add tendsto_id
    norm_num at this
    exact this.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun t : ℝ => -(slope (fun s : ℝ => s ^ x - s ^ (-x)) 1 t) / (1 + t))
      (𝓝[≠] (1 : ℝ)) (𝓝 (-(2 * x) / 2)) :=
    hslope.neg.div hden (by norm_num)
  have hval : -(2 * x) / 2 = -x := by ring
  rw [hval] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp only [slope_def_field, Real.one_rpow, sub_self, sub_zero, foldedKernel]
  have hfac : 1 - t ^ 2 = -(t - 1) * (1 + t) := by ring
  rw [hfac, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_neg]
  ring

/-- `foldedKernel x` is interval-integrable on `[1/2, 1]`. -/
private lemma foldedKernel_intervalIntegrable_half_one (x : ℝ) :
    IntervalIntegrable (foldedKernel x) volume (1 / 2) 1 := by
  let g : ℝ → ℝ := fun t => if t = 1 then -x else foldedKernel x t
  have hg_cont : ContinuousOn g (Set.Icc (1 / 2 : ℝ) 1) := by
    intro t ht
    by_cases ht1 : t = 1
    · subst ht1
      have htend : Tendsto g (𝓝[≠] (1 : ℝ)) (𝓝 (g 1)) := by
        simp only [g, ↓reduceIte]
        refine (tendsto_foldedKernel_one x).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : s ≠ 1 := Set.mem_compl_singleton_iff.mp hs
        simp [hs']
      have hcat : ContinuousAt g 1 := continuousAt_iff_punctured_nhds.mpr htend
      exact hcat.continuousWithinAt
    · have ht_pos : 0 < t := by linarith [ht.1]
      have ht_lt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
      have hden : 1 - t ^ 2 ≠ 0 := by nlinarith
      have hc1 : ContinuousAt (fun s : ℝ => s ^ x) t :=
        Real.continuousAt_rpow_const t x (Or.inl ht_pos.ne')
      have hc2 : ContinuousAt (fun s : ℝ => s ^ (-x)) t :=
        Real.continuousAt_rpow_const t (-x) (Or.inl ht_pos.ne')
      have hcf : ContinuousAt (foldedKernel x) t :=
        (hc1.sub hc2).div (continuousAt_const.sub (continuousAt_id.pow 2)) hden
      have hcg : ContinuousAt g t := by
        refine hcf.congr ?_
        filter_upwards [isOpen_ne.mem_nhds ht1] with s hs
        simp [g, hs]
      exact hcg.continuousWithinAt
  have hg_int : IntervalIntegrable g volume (1 / 2) 1 :=
    hg_cont.intervalIntegrable_of_Icc (by norm_num)
  refine hg_int.congr_ae ?_
  have hne : ∀ᵐ t ∂(volume.restrict (Set.uIoc (1 / 2 : ℝ) 1)), t ≠ 1 := by
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht _
    exact ht
  filter_upwards [hne] with t ht
  simp [g, ht]

/-- `foldedKernel x` is interval-integrable on `[0, 1/2]` for `-1 < x < 1`. -/
private lemma foldedKernel_intervalIntegrable_zero_half (x : ℝ) (hx1 : -1 < x) (hx2 : x < 1) :
    IntervalIntegrable (foldedKernel x) volume 0 (1 / 2) := by
  have hi1 : IntervalIntegrable (fun t : ℝ => t ^ x) volume 0 (1 / 2) :=
    intervalIntegral.intervalIntegrable_rpow' hx1
  have hi2 : IntervalIntegrable (fun t : ℝ => t ^ (-x)) volume 0 (1 / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hbound : IntervalIntegrable (fun t : ℝ => (4 / 3 : ℝ) * (t ^ x + t ^ (-x))) volume 0 (1 / 2) :=
    (hi1.add hi2).const_mul (4 / 3)
  have hmeas : AEStronglyMeasurable (foldedKernel x) (volume.restrict (Set.uIoc (0 : ℝ) (1 / 2))) := by
    apply Measurable.aestronglyMeasurable
    unfold foldedKernel
    fun_prop
  refine IntervalIntegrable.mono_fun hbound hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
  have ht0 : 0 < t := ht.1
  have ht1 : t ≤ 1 / 2 := ht.2
  have hden : (3 / 4 : ℝ) ≤ 1 - t ^ 2 := by nlinarith
  have hden_pos : 0 < 1 - t ^ 2 := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hpos : 0 ≤ (4 / 3 : ℝ) * (t ^ x + t ^ (-x)) := by
    have h1 : 0 ≤ t ^ x := Real.rpow_nonneg ht0.le x
    have h2 : 0 ≤ t ^ (-x) := Real.rpow_nonneg ht0.le (-x)
    positivity
  rw [abs_of_nonneg hpos]
  unfold foldedKernel
  rw [abs_div, abs_of_pos hden_pos]
  have hnum : |t ^ x - t ^ (-x)| ≤ t ^ x + t ^ (-x) := by
    have h1 : 0 ≤ t ^ x := Real.rpow_nonneg ht0.le x
    have h2 : 0 ≤ t ^ (-x) := Real.rpow_nonneg ht0.le (-x)
    calc |t ^ x - t ^ (-x)| ≤ |t ^ x| + |t ^ (-x)| := abs_sub _ _
      _ = t ^ x + t ^ (-x) := by rw [abs_of_nonneg h1, abs_of_nonneg h2]
  calc |t ^ x - t ^ (-x)| / (1 - t ^ 2)
      ≤ (t ^ x + t ^ (-x)) / (3 / 4) := by
        apply div_le_div₀ (by positivity) hnum (by norm_num) hden
    _ = (4 / 3 : ℝ) * (t ^ x + t ^ (-x)) := by ring

/-- `foldedKernel x` is interval-integrable on `[0, 1]` for `-1 < x < 1`. -/
private lemma foldedKernel_intervalIntegrable (x : ℝ) (hx1 : -1 < x) (hx2 : x < 1) :
    IntervalIntegrable (foldedKernel x) volume 0 1 :=
  (foldedKernel_intervalIntegrable_zero_half x hx1 hx2).trans
    (foldedKernel_intervalIntegrable_half_one x)

/-- Substitution `y = 1 / t` on the upper interval `[1 + δ, 1 / δ]`. -/
private lemma integral_inv_upper (x δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (∫ y in (1 + δ)..(1 / δ), 1 / ((y ^ 2 - 1) * y ^ x)) =
      ∫ t in δ..(1 / (1 + δ)), t ^ x / (1 - t ^ 2) := by
  have ha_le : δ ≤ 1 / (1 + δ) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hderiv : ∀ t ∈ Set.uIcc δ (1 / (1 + δ)),
      HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le ha_le] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact hasDerivAt_inv ht0
  have hcont_deriv : ContinuousOn (fun t : ℝ => -(t ^ 2)⁻¹) (Set.uIcc δ (1 / (1 + δ))) := by
    rw [Set.uIcc_of_le ha_le]
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 ht0)).neg.continuousWithinAt
  have hcont_f : ContinuousOn (fun y : ℝ => 1 / ((y ^ 2 - 1) * y ^ x))
      ((fun s : ℝ => s⁻¹) '' Set.uIcc δ (1 / (1 + δ))) := by
    intro y hy
    rcases hy with ⟨t, ht, rfl⟩
    rw [Set.uIcc_of_le ha_le] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le hδ0 ht.1
    have ht_lt1 : t < 1 := lt_of_le_of_lt ht.2 (by rw [div_lt_one (by linarith)]; linarith)
    have hy_gt1 : 1 < t⁻¹ := (one_lt_inv₀ ht_pos).mpr ht_lt1
    have hden : ((t⁻¹) ^ 2 - 1) * (t⁻¹) ^ x ≠ 0 := by
      have h1 : (t⁻¹) ^ 2 - 1 ≠ 0 := by nlinarith
      have h2 : (t⁻¹) ^ x ≠ 0 := (Real.rpow_pos_of_pos (inv_pos.mpr ht_pos) x).ne'
      exact mul_ne_zero h1 h2
    have hcont_pow : ContinuousAt (fun s : ℝ => s ^ x) t⁻¹ :=
      Real.continuousAt_rpow_const t⁻¹ x (Or.inl (inv_pos.mpr ht_pos).ne')
    exact (continuousAt_const.div (((continuousAt_id.pow 2).sub continuousAt_const).mul hcont_pow) hden).continuousWithinAt
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := δ) (b := 1 / (1 + δ))
    (f := fun s : ℝ => s⁻¹) (f' := fun s : ℝ => -(s ^ 2)⁻¹)
    (g := fun y : ℝ => 1 / ((y ^ 2 - 1) * y ^ x)) hderiv hcont_deriv hcont_f
  have hinv1 : (1 / (1 + δ))⁻¹ = 1 + δ := by field_simp
  have hinv2 : δ⁻¹ = 1 / δ := (one_div δ).symm
  rw [hinv1, hinv2, intervalIntegral.integral_symm (1 + δ) (1 / δ)] at hsub
  have heq : (∫ t in δ..(1 / (1 + δ)), (1 / (((t⁻¹) ^ 2 - 1) * (t⁻¹) ^ x)) * -(t ^ 2)⁻¹) =
      -(∫ t in δ..(1 / (1 + δ)), t ^ x / (1 - t ^ 2)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le ha_le] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le hδ0 ht.1
    have ht_lt1 : t < 1 := lt_of_le_of_lt ht.2 (by rw [div_lt_one (by linarith)]; linarith)
    have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
    have hinv_rpow : (t⁻¹) ^ x = (t ^ x)⁻¹ := Real.inv_rpow ht_pos.le x
    rw [hinv_rpow]
    have htx : t ^ x ≠ 0 := (Real.rpow_pos_of_pos ht_pos x).ne'
    have ht0 : t ≠ 0 := ht_pos.ne'
    field_simp
  dsimp only [Function.comp_apply] at hsub
  linarith

/-- Decomposition of `kernelTrunc x δ` into the folded integral plus boundary remainder. -/
private lemma kernelTrunc_eq_folded_add_rem (x δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    kernelTrunc x δ =
      (∫ t in δ..(1 - δ), foldedKernel x t) +
        ∫ t in (1 - δ)..(1 / (1 + δ)), t ^ x / (1 - t ^ 2) := by
  unfold kernelTrunc
  rw [integral_inv_upper x δ hδ0 hδ1]
  have hcont_pos : ∀ a b : ℝ, 0 < a → b < 1 → a ≤ b →
      IntervalIntegrable (fun t : ℝ => t ^ x / (1 - t ^ 2)) volume a b := by
    intro a b ha hb hab
    refine ContinuousOn.intervalIntegrable_of_Icc hab fun t ht => ?_
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hb
    have hden : 1 - t ^ 2 ≠ 0 := by nlinarith
    have hcp : ContinuousAt (fun s : ℝ => s ^ x) t :=
      Real.continuousAt_rpow_const t x (Or.inl ht0.ne')
    exact (hcp.div (continuousAt_const.sub (continuousAt_id.pow 2)) hden).continuousWithinAt
  have h1m_le : 1 - δ ≤ 1 / (1 + δ) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have h1p_lt : 1 / (1 + δ) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hi_left : IntervalIntegrable (fun t : ℝ => t ^ x / (1 - t ^ 2)) volume δ (1 - δ) :=
    hcont_pos δ (1 - δ) hδ0 (by linarith) (by linarith)
  have hi_right : IntervalIntegrable (fun t : ℝ => t ^ x / (1 - t ^ 2)) volume (1 - δ) (1 / (1 + δ)) :=
    hcont_pos (1 - δ) (1 / (1 + δ)) (by linarith) h1p_lt h1m_le
  rw [← intervalIntegral.integral_add_adjacent_intervals hi_left hi_right]
  have hi_lower : IntervalIntegrable (fun y : ℝ => 1 / ((y ^ 2 - 1) * y ^ x)) volume δ (1 - δ) := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) fun t ht => ?_
    have ht0 : 0 < t := lt_of_lt_of_le hδ0 ht.1
    have ht1 : t < 1 := by linarith [ht.2]
    have hden : (t ^ 2 - 1) * t ^ x ≠ 0 :=
      mul_ne_zero (by nlinarith) (Real.rpow_pos_of_pos ht0 x).ne'
    have hcp : ContinuousAt (fun s : ℝ => s ^ x) t :=
      Real.continuousAt_rpow_const t x (Or.inl ht0.ne')
    exact (continuousAt_const.div (((continuousAt_id.pow 2).sub continuousAt_const).mul hcp) hden).continuousWithinAt
  rw [← add_assoc, ← intervalIntegral.integral_add hi_lower hi_left]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le (by linarith)] at ht
  have ht0 : 0 < t := lt_of_lt_of_le hδ0 ht.1
  have ht1 : t < 1 := by linarith [ht.2]
  have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
  have ht2m1 : t ^ 2 - 1 ≠ 0 := by nlinarith
  have htx : t ^ x ≠ 0 := (Real.rpow_pos_of_pos ht0 x).ne'
  unfold foldedKernel
  rw [Real.rpow_neg ht0.le]
  field_simp
  ring

/-- The boundary mismatch integral `∫_{1-δ}^{1/(1+δ)} t^x / (1 - t^2) dt` vanishes as `δ → 0⁺`. -/
private lemma tendsto_rem_zero (x : ℝ) :
    Tendsto (fun δ : ℝ => ∫ t in (1 - δ)..(1 / (1 + δ)), t ^ x / (1 - t ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let C : ℝ := max (1 : ℝ) ((1 / 2 : ℝ) ^ x)
  have hC_pos : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
  have hbound : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ‖∫ t in (1 - δ)..(1 / (1 + δ)), t ^ x / (1 - t ^ 2)‖ ≤ C * δ := by
    have hmem : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [hmem] with δ hδ
    have hδ0 : 0 < δ := hδ.1
    have hδ1 : δ < 1 / 2 := hδ.2
    have hle : 1 - δ ≤ 1 / (1 + δ) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 - δ) (b := 1 / (1 + δ))
      (C := C * ((1 + δ) / δ)) (f := fun t : ℝ => t ^ x / (1 - t ^ 2)) ?_
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hnorm
      have hlen : 1 / (1 + δ) - (1 - δ) = δ ^ 2 / (1 + δ) := by
        field_simp
        ring
      rw [hlen] at hnorm
      have hsimp : C * ((1 + δ) / δ) * (δ ^ 2 / (1 + δ)) = C * δ := by
        have h1 : 1 + δ ≠ 0 := by linarith
        have h2 : δ ≠ 0 := hδ0.ne'
        field_simp
      rwa [hsimp] at hnorm
    · intro t ht
      rw [Set.uIoc_of_le hle] at ht
      have ht_lo : (1 / 2 : ℝ) ≤ t := by linarith [ht.1]
      have ht_pos : 0 < t := by linarith
      have ht_hi : t ≤ 1 / (1 + δ) := ht.2
      have ht_le1 : t ≤ 1 := le_trans ht_hi (by rw [div_le_one (by linarith)]; linarith)
      have htx_le : t ^ x ≤ C := by
        by_cases hx : 0 ≤ x
        · exact le_trans (Real.rpow_le_rpow ht_pos.le ht_le1 hx |>.trans (by simp)) (le_max_left _ _)
        · push Not at hx
          have h1 : t ^ x ≤ (1 / 2 : ℝ) ^ x :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) ht_lo hx.le
          exact le_trans h1 (le_max_right _ _)
      have h1mt : δ / (1 + δ) ≤ 1 - t := by
        have : 1 - 1 / (1 + δ) = δ / (1 + δ) := by field_simp; ring
        linarith
      have h1mt2 : δ / (1 + δ) ≤ 1 - t ^ 2 := by
        have hfac : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
        rw [hfac]
        nlinarith [ht_pos]
      have h1mt2_pos : 0 < 1 - t ^ 2 := lt_of_lt_of_le (by positivity) h1mt2
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg ht_pos.le x) h1mt2_pos.le)]
      calc t ^ x / (1 - t ^ 2)
          ≤ C / (δ / (1 + δ)) := div_le_div₀ hC_pos htx_le (by positivity) h1mt2
        _ = C * ((1 + δ) / δ) := by field_simp
  have hCδ : Tendsto (fun δ : ℝ => C * δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun δ : ℝ => C * δ) (𝓝 (0 : ℝ)) (𝓝 (C * 0)) :=
      tendsto_const_nhds.mul tendsto_id
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact squeeze_zero_norm' hbound hCδ

/-- `kernelTrunc x δ` tends to `∫ t in 0..1, foldedKernel x t` as `δ → 0⁺` for `-1 < x < 1`. -/
private lemma tendsto_kernelTrunc (x : ℝ) (hx1 : -1 < x) (hx2 : x < 1) :
    Tendsto (kernelTrunc x) (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..1, foldedKernel x t)) := by
  have hint : IntervalIntegrable (foldedKernel x) volume 0 1 :=
    foldedKernel_intervalIntegrable x hx1 hx2
  have hint_uIcc : IntegrableOn (foldedKernel x) (Set.uIcc (0 : ℝ) 1) volume := by
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact hint.1.congr_set_ae Ioc_ae_eq_Icc.symm
  have hcont_prim : ContinuousOn (fun b : ℝ => ∫ t in (0 : ℝ)..b, foldedKernel x t) (Set.Icc 0 1) := by
    simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
      intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) hint_uIcc
  have h1 : Tendsto (fun δ : ℝ => ∫ t in (0 : ℝ)..(1 - δ), foldedKernel x t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..1, foldedKernel x t)) := by
    have hmap : Tendsto (fun δ : ℝ => 1 - δ) (𝓝[>] (0 : ℝ)) (𝓝[Set.Icc (0 : ℝ) 1] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h : Tendsto (fun δ : ℝ => (1 : ℝ) - δ) (𝓝 (0 : ℝ)) (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub tendsto_id
        rw [sub_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
        exact ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
    exact (hcont_prim 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp hmap
  have h0 : Tendsto (fun δ : ℝ => ∫ t in (0 : ℝ)..δ, foldedKernel x t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hmap : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝[Set.Icc (0 : ℝ) 1] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
      exact ⟨hδ.1.le, by linarith [hδ.2]⟩
    have hc := (hcont_prim 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp hmap
    simpa [Function.comp_def] using hc
  have hmain : Tendsto (fun δ : ℝ => ∫ t in δ..(1 - δ), foldedKernel x t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..1, foldedKernel x t)) := by
    have hsub := h1.sub h0
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
    have hmem_δ : δ ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      exact ⟨hδ.1.le, by linarith [hδ.2]⟩
    have hmem_1mδ : 1 - δ ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      exact ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
    have hi1 : IntervalIntegrable (foldedKernel x) volume 0 δ :=
      hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem_δ)
    have hi2 : IntervalIntegrable (foldedKernel x) volume δ (1 - δ) :=
      hint.mono_set (Set.uIcc_subset_uIcc hmem_δ hmem_1mδ)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    linarith
  have htot := hmain.add (tendsto_rem_zero x)
  rw [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
  exact (kernelTrunc_eq_folded_add_rem x δ hδ.1 hδ.2).symm

/-- Explicit form of `omegaEpsDev eps0 kappa x a`. -/
private lemma omegaEpsDev_eq (eps0 kappa x a : ℝ) :
    omegaEpsDev eps0 kappa x a = a * (kappa / |a| ^ (2 + x)) := by
  unfold omegaEpsDev epsModel
  ring

/-- `omegaEpsDev` is odd. -/
private lemma omegaEpsDev_neg (eps0 kappa x a : ℝ) :
    omegaEpsDev eps0 kappa x (-a) = -omegaEpsDev eps0 kappa x a := by
  simp only [omegaEpsDev_eq, abs_neg]
  ring

/-- For `a > 0`, `omegaEpsDev eps0 kappa x a = kappa / a ^ (1 + x)`. -/
private lemma omegaEpsDev_of_pos (eps0 kappa x a : ℝ) (ha : 0 < a) :
    omegaEpsDev eps0 kappa x a = kappa / a ^ (1 + x) := by
  rw [omegaEpsDev_eq, abs_of_pos ha]
  have hpow : a ^ (2 + x) = a * a ^ (1 + x) := by
    have h2 : (2 : ℝ) + x = 1 + (1 + x) := by ring
    rw [h2, Real.rpow_add ha, Real.rpow_one]
  rw [hpow]
  have ha0 : a ≠ 0 := ha.ne'
  have hax : a ^ (1 + x) ≠ 0 := (Real.rpow_pos_of_pos ha (1 + x)).ne'
  field_simp

/-- Decomposition of `pvRegion ω δ` into three disjoint open intervals for small `δ > 0`. -/
private lemma pvRegion_eq_union {ω δ : ℝ} (hω : 0 < ω) (hδ0 : 0 < δ)
    (hδ1 : δ < ω / 2) (hδ2 : δ < 1 / (2 * ω)) :
    pvRegion ω δ = Set.Ioo (-1 / δ) (-δ) ∪ Set.Ioo δ (ω - δ) ∪ Set.Ioo (ω + δ) (1 / δ) := by
  have hω_lt_inv : ω + δ < 1 / δ := by
    have h1 : 2 * ω < 1 / δ := by
      rw [lt_div_iff₀ hδ0]
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ω)).mp hδ2
      linarith
    linarith
  ext a
  simp only [pvRegion, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioo]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases ha : a < 0
    · left; left
      rw [abs_of_neg ha] at h2 h3
      exact ⟨by linarith [neg_div δ 1], by linarith⟩
    · push Not at ha
      have ha_pos : 0 < a := by
        rw [abs_of_nonneg ha] at h2
        linarith
      rw [abs_of_pos ha_pos] at h2 h3
      rw [lt_abs] at h1
      rcases h1 with h1 | h1
      · right; exact ⟨by linarith, h3⟩
      · left; right; exact ⟨h2, by linarith⟩
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · have ha_neg : a < 0 := by linarith
      have hneg1 : -1 / δ = -(1 / δ) := by ring
      rw [hneg1] at h1
      refine ⟨?_, ?_, ?_⟩
      · rw [abs_of_neg (by linarith : a - ω < 0)]; linarith
      · rw [abs_of_neg ha_neg]; linarith
      · rw [abs_of_neg ha_neg]; linarith
    · have ha_pos : 0 < a := by linarith
      refine ⟨?_, ?_, ?_⟩
      · rw [abs_of_neg (by linarith : a - ω < 0)]; linarith
      · rw [abs_of_pos ha_pos]; exact h1
      · rw [abs_of_pos ha_pos]; linarith
    · have ha_pos : 0 < a := by linarith
      refine ⟨?_, ?_, ?_⟩
      · rw [abs_of_pos (by linarith : 0 < a - ω)]; linarith
      · rw [abs_of_pos ha_pos]; linarith
      · rw [abs_of_pos ha_pos]; exact h2

/-- The middle remainder `∫_{ω-δ}^{ω+δ} omegaEpsDev(b) / (b + ω) db` vanishes as `δ → 0⁺`. -/
private lemma tendsto_mid_rem_zero (eps0 kappa x ω : ℝ) (hω : 0 < ω) :
    Tendsto (fun δ : ℝ => ∫ b in (ω - δ)..(ω + δ), omegaEpsDev eps0 kappa x b / (b + ω))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hcont : ContinuousOn (fun b : ℝ => omegaEpsDev eps0 kappa x b / (b + ω))
      (Set.Icc (ω / 2) (3 * ω / 2)) := by
    intro b hb
    have hb_pos : 0 < b := by linarith [hb.1]
    have hbw : b + ω ≠ 0 := by linarith
    have hc1 : ContinuousAt (fun s : ℝ => s * (kappa / |s| ^ (2 + x))) b := by
      have hpow : ContinuousAt (fun s : ℝ => |s| ^ (2 + x)) b :=
        (Real.continuousAt_rpow_const |b| (2 + x) (Or.inl (abs_pos.mpr hb_pos.ne').ne')).comp
          continuous_abs.continuousAt
      exact continuousAt_id.mul (continuousAt_const.div hpow (Real.rpow_pos_of_pos (abs_pos.mpr hb_pos.ne') _).ne')
    simp_rw [omegaEpsDev_eq]
    exact (hc1.div (continuousAt_id.add continuousAt_const) hbw).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hM_nonneg : 0 ≤ M := by
    have h := hM ω ⟨by linarith, by linarith⟩
    exact le_trans (norm_nonneg _) h
  have hbound : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ‖∫ b in (ω - δ)..(ω + δ), omegaEpsDev eps0 kappa x b / (b + ω)‖ ≤ M * (2 * δ) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < ω / 2)] with δ hδ
    have hle : ω - δ ≤ ω + δ := by linarith [hδ.1]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := ω - δ) (b := ω + δ)
      (C := M) (f := fun b : ℝ => omegaEpsDev eps0 kappa x b / (b + ω)) ?_
    · rw [show ω + δ - (ω - δ) = 2 * δ by ring, abs_of_nonneg (by linarith [hδ.1])] at hnorm
      exact hnorm
    · intro b hb
      rw [Set.uIoc_of_le hle] at hb
      exact hM b ⟨by linarith [hb.1, hδ.2], by linarith [hb.2, hδ.2]⟩
  have hMδ : Tendsto (fun δ : ℝ => M * (2 * δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun δ : ℝ => M * (2 * δ)) (𝓝 (0 : ℝ)) (𝓝 (M * (2 * 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.mul tendsto_id)
    simp only [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact squeeze_zero_norm' hbound hMδ

/-- The upper-cutoff mismatch `∫_{ω/δ}^{1/(ω*δ)} dy / ((y^2 - 1) y^x)` vanishes as `δ → 0⁺`. -/
private lemma tendsto_tail_rem_zero (x ω : ℝ) (hx1 : -1 < x) (hω : 0 < ω) :
    Tendsto (fun δ : ℝ => ∫ y in (ω / δ)..(1 / (ω * δ)), 1 / ((y ^ 2 - 1) * y ^ x))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let c : ℝ := min ω (1 / ω)
  have hc_pos : 0 < c := lt_min hω (by positivity)
  have h1px : 0 < 1 + x := by linarith
  have hbound : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ‖∫ y in (ω / δ)..(1 / (ω * δ)), 1 / ((y ^ 2 - 1) * y ^ x)‖ ≤
        (2 / (1 + x)) * c ^ (-(1 + x)) * δ ^ (1 + x) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < c / 2)] with δ hδ
    have hδ0 : 0 < δ := hδ.1
    have hδc : δ < c / 2 := hδ.2
    let a : ℝ := ω / δ
    let b : ℝ := 1 / (ω * δ)
    let m : ℝ := min a b
    let M : ℝ := max a b
    have hm_eq : m = c / δ := by
      simp only [m, a, b, c]
      rw [show 1 / (ω * δ) = (1 / ω) / δ by ring, min_div_div_right hδ0.le]
    have hm_ge2 : 2 ≤ m := by
      rw [hm_eq, le_div_iff₀ hδ0]
      linarith
    have hm_pos : 0 < m := by linarith
    have hmM : m ≤ M := min_le_max
    have hsymm : ‖∫ y in a..b, 1 / ((y ^ 2 - 1) * y ^ x)‖ =
        ‖∫ y in m..M, 1 / ((y ^ 2 - 1) * y ^ x)‖ := by
      by_cases hab : a ≤ b
      · simp [m, M, min_eq_left hab, max_eq_right hab]
      · push Not at hab
        rw [intervalIntegral.integral_symm b a, norm_neg]
        simp [m, M, min_eq_right hab.le, max_eq_left hab.le]
    rw [hsymm]
    have hcont_g : ContinuousOn (fun y : ℝ => 1 / ((y ^ 2 - 1) * y ^ x)) (Set.Icc m M) := by
      intro y hy
      have hy2 : 2 ≤ y := le_trans hm_ge2 hy.1
      have hy_pos : 0 < y := by linarith
      have hden : (y ^ 2 - 1) * y ^ x ≠ 0 :=
        mul_ne_zero (by nlinarith) (Real.rpow_pos_of_pos hy_pos x).ne'
      have hcp : ContinuousAt (fun s : ℝ => s ^ x) y :=
        Real.continuousAt_rpow_const y x (Or.inl hy_pos.ne')
      exact (continuousAt_const.div (((continuousAt_id.pow 2).sub continuousAt_const).mul hcp) hden).continuousWithinAt
    have hcont_dom : ContinuousOn (fun y : ℝ => 2 * y ^ (-(2 + x))) (Set.Icc m M) := by
      intro y hy
      have hy_pos : 0 < y := lt_of_lt_of_le hm_pos hy.1
      exact (continuousAt_const.mul (Real.continuousAt_rpow_const y (-(2 + x)) (Or.inl hy_pos.ne'))).continuousWithinAt
    have hle_int : ∫ y in m..M, 1 / ((y ^ 2 - 1) * y ^ x) ≤ ∫ y in m..M, 2 * y ^ (-(2 + x)) := by
      refine intervalIntegral.integral_mono_on hmM (hcont_g.intervalIntegrable_of_Icc hmM)
        (hcont_dom.intervalIntegrable_of_Icc hmM) fun y hy => ?_
      have hy2 : 2 ≤ y := le_trans hm_ge2 hy.1
      have hy_pos : 0 < y := by linarith
      have hy2m1 : y ^ 2 / 2 ≤ y ^ 2 - 1 := by nlinarith
      have h1 : 0 < y ^ 2 / 2 := by positivity
      have h2 : 0 < y ^ x := Real.rpow_pos_of_pos hy_pos x
      have h3 : (y ^ 2 / 2) * y ^ x ≤ (y ^ 2 - 1) * y ^ x :=
        mul_le_mul_of_nonneg_right hy2m1 h2.le
      calc 1 / ((y ^ 2 - 1) * y ^ x)
          ≤ 1 / ((y ^ 2 / 2) * y ^ x) := one_div_le_one_div_of_le (by positivity) h3
        _ = 2 * (y ^ 2 * y ^ x)⁻¹ := by ring
        _ = 2 * (y ^ (2 + x))⁻¹ := by
          rw [Real.rpow_add hy_pos, Real.rpow_two]
        _ = 2 * y ^ (-(2 + x)) := by rw [Real.rpow_neg hy_pos.le]
    have hnonneg_int : 0 ≤ ∫ y in m..M, 1 / ((y ^ 2 - 1) * y ^ x) := by
      refine intervalIntegral.integral_nonneg hmM fun y hy => ?_
      have hy2 : 2 ≤ y := le_trans hm_ge2 hy.1
      have hy_pos : 0 < y := by linarith
      have h1 : 0 < y ^ 2 - 1 := by nlinarith
      have h2 : 0 < y ^ x := Real.rpow_pos_of_pos hy_pos x
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg_int]
    have hdom_eval : ∫ y in m..M, 2 * y ^ (-(2 + x)) =
        (2 / (1 + x)) * (m ^ (-(1 + x)) - M ^ (-(1 + x))) := by
      rw [intervalIntegral.integral_const_mul]
      have hnotmem : (0 : ℝ) ∉ Set.uIcc m M := by
        rw [Set.uIcc_of_le hmM]
        intro h0
        linarith [h0.1]
      have hne : -(2 + x) ≠ -1 := by linarith
      rw [integral_rpow (Or.inr ⟨hne, hnotmem⟩)]
      have hexp : -(2 + x) + 1 = -(1 + x) := by ring
      rw [hexp]
      have hne' : (1 + x) ≠ 0 := h1px.ne'
      field_simp
      ring
    have hM_nonneg : 0 ≤ M ^ (-(1 + x)) := Real.rpow_nonneg (le_trans hm_pos.le hmM) _
    have hm_pow : m ^ (-(1 + x)) = c ^ (-(1 + x)) * δ ^ (1 + x) := by
      rw [hm_eq, Real.div_rpow hc_pos.le hδ0.le, Real.rpow_neg hδ0.le, div_inv_eq_mul]
    calc ∫ y in m..M, 1 / ((y ^ 2 - 1) * y ^ x)
        ≤ (2 / (1 + x)) * (m ^ (-(1 + x)) - M ^ (-(1 + x))) := by linarith
      _ ≤ (2 / (1 + x)) * m ^ (-(1 + x)) := by
          have : 0 ≤ 2 / (1 + x) := by positivity
          nlinarith
      _ = (2 / (1 + x)) * c ^ (-(1 + x)) * δ ^ (1 + x) := by rw [hm_pow]; ring
  have hrhs : Tendsto (fun δ : ℝ => (2 / (1 + x)) * c ^ (-(1 + x)) * δ ^ (1 + x))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hp : Tendsto (fun δ : ℝ => δ ^ (1 + x)) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (1 + x))) :=
      (Real.continuous_rpow_const h1px.le).tendsto 0
    rw [Real.zero_rpow h1px.ne'] at hp
    have h := (tendsto_const_nhds (x := (2 / (1 + x)) * c ^ (-(1 + x)))).mul hp
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact squeeze_zero_norm' hbound hrhs

theorem solution (eps0 kappa x : ℝ) (heps0 : 0 < eps0)
    (hkappa : 0 ≤ kappa) (hx1 : -1 < x) (hx2 : x < 1) :
    (∃ P : ℝ, Tendsto (kernelTrunc x) (𝓝[>] 0) (𝓝 P)) ∧
    ∀ ω : ℝ, 0 < ω →
      HasHilbert (omegaEpsDev eps0 kappa x) ω (kappaOne kappa x / ω ^ (1 + x)) := by
  have hP := tendsto_kernelTrunc x hx1 hx2
  refine ⟨⟨_, hP⟩, ?_⟩
  intro ω hω
  let f : ℝ → ℝ := omegaEpsDev eps0 kappa x
  have hf_cont_nz : ∀ a : ℝ, a ≠ 0 → ContinuousAt f a := by
    intro a ha
    have hpow : ContinuousAt (fun s : ℝ => |s| ^ (2 + x)) a :=
      (Real.continuousAt_rpow_const |a| (2 + x) (Or.inl (abs_pos.mpr ha).ne')).comp
        continuous_abs.continuousAt
    have h1 : ContinuousAt (fun s : ℝ => s * (kappa / |s| ^ (2 + x))) a :=
      continuousAt_id.mul (continuousAt_const.div hpow (Real.rpow_pos_of_pos (abs_pos.mpr ha) _).ne')
    have heq : f = fun s : ℝ => s * (kappa / |s| ^ (2 + x)) := funext (omegaEpsDev_eq eps0 kappa x)
    rwa [heq]
  have hsmall : Set.Ioo (0 : ℝ) (min (ω / 2) (1 / (2 * ω))) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (lt_min (by positivity) (by positivity))
  have hcont_seg : ∀ u v : ℝ, u ≤ v → (0 ∉ Set.Icc u v) → (ω ∉ Set.Icc u v) →
      ContinuousOn (fun a : ℝ => f a / (a - ω)) (Set.Icc u v) := by
    intro u v _ h0 hωm a ha
    have ha0 : a ≠ 0 := fun h => h0 (h ▸ ha)
    have haω : a - ω ≠ 0 := sub_ne_zero.mpr fun h => hωm (h ▸ ha)
    exact ((hf_cont_nz a ha0).div (continuousAt_id.sub continuousAt_const) haω).continuousWithinAt
  have hint_Ioo : ∀ u v : ℝ, u ≤ v → (0 ∉ Set.Icc u v) → (ω ∉ Set.Icc u v) →
      IntegrableOn (fun a : ℝ => f a / (a - ω)) (Set.Ioo u v) := by
    intro u v huv h0 hωm
    have hi : IntegrableOn (fun a : ℝ => f a / (a - ω)) (Set.Icc u v) :=
      (hcont_seg u v huv h0 hωm).integrableOn_Icc
    exact hi.mono_set Set.Ioo_subset_Icc_self
  constructor
  · -- Part 1 of HasHilbert: eventual integrability on pvRegion ω δ
    filter_upwards [hsmall] with δ hδ
    have hδ0 : 0 < δ := hδ.1
    have hδ1 : δ < ω / 2 := lt_of_lt_of_le hδ.2 (min_le_left _ _)
    have hδ2 : δ < 1 / (2 * ω) := lt_of_lt_of_le hδ.2 (min_le_right _ _)
    have hω_lt_inv : ω + δ < 1 / δ := by
      have h1 : 2 * ω < 1 / δ := by
        rw [lt_div_iff₀ hδ0]
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ω)).mp hδ2
        linarith
      linarith
    have hinv_gt : δ < 1 / δ := by linarith
    rw [pvRegion_eq_union hω hδ0 hδ1 hδ2]
    refine ((hint_Ioo (-1 / δ) (-δ) ?_ ?_ ?_).union (hint_Ioo δ (ω - δ) ?_ ?_ ?_)).union
      (hint_Ioo (ω + δ) (1 / δ) ?_ ?_ ?_)
    · have : -1 / δ = -(1 / δ) := by ring
      linarith
    · intro h0; linarith [h0.2]
    · intro hωm; linarith [hωm.2]
    · linarith
    · intro h0; linarith [h0.1]
    · intro hωm; linarith [hωm.2]
    · linarith
    · intro h0; linarith [h0.1]
    · intro hωm; linarith [hωm.1]
  · -- Part 2 of HasHilbert: limit of hilbertTrunc f ω δ as δ → 0⁺
    have hlim_k : Tendsto (fun δ : ℝ => kernelTrunc x (δ / ω)) (𝓝[>] (0 : ℝ))
        (𝓝 (limUnder (𝓝[>] (0 : ℝ)) (kernelTrunc x))) := by
      have hlim_eq : limUnder (𝓝[>] (0 : ℝ)) (kernelTrunc x) = ∫ t in (0 : ℝ)..1, foldedKernel x t :=
        hP.limUnder_eq
      rw [hlim_eq]
      have hdiv : Tendsto (fun δ : ℝ => δ / ω) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h : Tendsto (fun δ : ℝ => δ / ω) (𝓝 (0 : ℝ)) (𝓝 (0 / ω)) :=
            tendsto_id.div_const ω
          rw [zero_div] at h
          exact h.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with δ hδ
          exact div_pos hδ hω
      exact hP.comp hdiv
    have hmain_lim : Tendsto (fun δ : ℝ =>
        (2 * kappa / Real.pi * kernelTrunc x (δ / ω)) / ω ^ (1 + x) +
        (2 * kappa / (Real.pi * ω ^ (1 + x))) *
          (∫ y in (ω / δ)..(1 / (ω * δ)), 1 / ((y ^ 2 - 1) * y ^ x)) +
        (1 / Real.pi) * (∫ b in (ω - δ)..(ω + δ), f b / (b + ω)))
        (𝓝[>] (0 : ℝ)) (𝓝 (kappaOne kappa x / ω ^ (1 + x))) := by
      have h1 : Tendsto (fun δ : ℝ => (2 * kappa / Real.pi * kernelTrunc x (δ / ω)) / ω ^ (1 + x))
          (𝓝[>] (0 : ℝ)) (𝓝 (kappaOne kappa x / ω ^ (1 + x))) := by
        unfold kappaOne
        exact ((tendsto_const_nhds.mul hlim_k).div_const (ω ^ (1 + x)))
      have h2 : Tendsto (fun δ : ℝ => (2 * kappa / (Real.pi * ω ^ (1 + x))) *
          (∫ y in (ω / δ)..(1 / (ω * δ)), 1 / ((y ^ 2 - 1) * y ^ x)))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := 2 * kappa / (Real.pi * ω ^ (1 + x)))).mul
          (tendsto_tail_rem_zero x ω hx1 hω)
      have h3 : Tendsto (fun δ : ℝ => (1 / Real.pi) *
          (∫ b in (ω - δ)..(ω + δ), f b / (b + ω)))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := 1 / Real.pi)).mul
          (tendsto_mid_rem_zero eps0 kappa x ω hω)
      have htot := (h1.add h2).add h3
      simpa using htot
    refine hmain_lim.congr' ?_
    filter_upwards [hsmall] with δ hδ
    have hδ0 : 0 < δ := hδ.1
    have hδ1 : δ < ω / 2 := lt_of_lt_of_le hδ.2 (min_le_left _ _)
    have hδ2 : δ < 1 / (2 * ω) := lt_of_lt_of_le hδ.2 (min_le_right _ _)
    have hω_lt_inv : ω + δ < 1 / δ := by
      have h1 : 2 * ω < 1 / δ := by
        rw [lt_div_iff₀ hδ0]
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ω)).mp hδ2
        linarith
      linarith
    have hinv_gt : δ < 1 / δ := by linarith
    have hneg_le : -1 / δ ≤ -δ := by
      have hnd : (-1 : ℝ) / δ = -(1 / δ) := neg_div δ 1
      linarith
    have hi1 : IntegrableOn (fun a : ℝ => f a / (a - ω)) (Set.Ioo (-1 / δ) (-δ)) :=
      hint_Ioo (-1 / δ) (-δ) hneg_le
        (fun h => by linarith [h.2]) (fun h => by linarith [h.2])
    have hi2 : IntegrableOn (fun a : ℝ => f a / (a - ω)) (Set.Ioo δ (ω - δ)) :=
      hint_Ioo δ (ω - δ) (by linarith) (fun h => by linarith [h.1]) (fun h => by linarith [h.2])
    have hi3 : IntegrableOn (fun a : ℝ => f a / (a - ω)) (Set.Ioo (ω + δ) (1 / δ)) :=
      hint_Ioo (ω + δ) (1 / δ) (by linarith) (fun h => by linarith [h.1]) (fun h => by linarith [h.1])
    have hdisj12 : Disjoint (Set.Ioo (-1 / δ) (-δ)) (Set.Ioo δ (ω - δ)) :=
      Set.disjoint_left.mpr fun a h1 h2 => by linarith [h1.2, h2.1]
    have hdisj12_3 : Disjoint (Set.Ioo (-1 / δ) (-δ) ∪ Set.Ioo δ (ω - δ)) (Set.Ioo (ω + δ) (1 / δ)) :=
      Set.disjoint_left.mpr fun a h1 h2 => by
        rcases h1 with h1 | h1
        · linarith [h1.2, h2.1]
        · linarith [h1.2, h2.1]
    have hset_int : ∫ a in pvRegion ω δ, f a / (a - ω) =
        (∫ a in (-1 / δ)..(-δ), f a / (a - ω)) +
        (∫ a in δ..(ω - δ), f a / (a - ω)) +
        (∫ a in (ω + δ)..(1 / δ), f a / (a - ω)) := by
      rw [pvRegion_eq_union hω hδ0 hδ1 hδ2]
      rw [setIntegral_union hdisj12_3 measurableSet_Ioo (hi1.union hi2) hi3]
      rw [setIntegral_union hdisj12 measurableSet_Ioo hi1 hi2]
      have heq1 : ∫ a in Set.Ioo (-1 / δ) (-δ), f a / (a - ω) = ∫ a in (-1 / δ)..(-δ), f a / (a - ω) := by
        rw [intervalIntegral.integral_of_le hneg_le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have heq2 : ∫ a in Set.Ioo δ (ω - δ), f a / (a - ω) = ∫ a in δ..(ω - δ), f a / (a - ω) := by
        rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have heq3 : ∫ a in Set.Ioo (ω + δ) (1 / δ), f a / (a - ω) = ∫ a in (ω + δ)..(1 / δ), f a / (a - ω) := by
        rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
      rw [heq1, heq2, heq3]
    -- Substitute a = -b on (-1/δ)..(-δ)
    have hneg_int : ∫ a in (-1 / δ)..(-δ), f a / (a - ω) = ∫ b in δ..(1 / δ), f b / (b + ω) := by
      have h1 : (-1 / δ : ℝ) = -(1 / δ) := by ring
      rw [h1]
      have hcomp := intervalIntegral.integral_comp_neg (f := fun a : ℝ => f a / (a - ω)) (a := δ) (b := 1 / δ)
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun b _ => ?_
      have hodd : f (-b) = -f b := omegaEpsDev_neg eps0 kappa x b
      have hneg : -b - ω = -(b + ω) := by ring
      rw [hodd, hneg, div_eq_mul_inv, div_eq_mul_inv, inv_neg]
      ring
    -- Split ∫ δ..(1/δ) f b / (b + ω) into 3 pieces
    have hcont_plus : ∀ u v : ℝ, 0 < u → u ≤ v →
        IntervalIntegrable (fun b : ℝ => f b / (b + ω)) volume u v := by
      intro u v hu huv
      refine ContinuousOn.intervalIntegrable_of_Icc huv fun b hb => ?_
      have hb0 : 0 < b := lt_of_lt_of_le hu hb.1
      have hbw : b + ω ≠ 0 := by linarith
      exact ((hf_cont_nz b hb0.ne').div (continuousAt_id.add continuousAt_const) hbw).continuousWithinAt
    have hplus_split : ∫ b in δ..(1 / δ), f b / (b + ω) =
        (∫ b in δ..(ω - δ), f b / (b + ω)) +
        (∫ b in (ω - δ)..(ω + δ), f b / (b + ω)) +
        (∫ b in (ω + δ)..(1 / δ), f b / (b + ω)) := by
      have hp1 : IntervalIntegrable (fun b : ℝ => f b / (b + ω)) volume δ (ω - δ) :=
        hcont_plus δ (ω - δ) hδ0 (by linarith)
      have hp2 : IntervalIntegrable (fun b : ℝ => f b / (b + ω)) volume (ω - δ) (ω + δ) :=
        hcont_plus (ω - δ) (ω + δ) (by linarith) (by linarith)
      have hp3 : IntervalIntegrable (fun b : ℝ => f b / (b + ω)) volume (ω + δ) (1 / δ) :=
        hcont_plus (ω + δ) (1 / δ) (by linarith) (by linarith)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hp1.trans hp2) hp3,
        ← intervalIntegral.integral_add_adjacent_intervals hp1 hp2]
    -- Combine f b / (b - ω) + f b / (b + ω) = 2 * kappa / ((b^2 - ω^2) * b^x)
    have hcomb_eq : ∀ b : ℝ, 0 < b → b ≠ ω →
        f b / (b - ω) + f b / (b + ω) = 2 * kappa / ((b ^ 2 - ω ^ 2) * b ^ x) := by
      intro b hb hbw
      have hfb : f b = kappa / b ^ (1 + x) := omegaEpsDev_of_pos eps0 kappa x b hb
      rw [hfb]
      have hb1 : b ^ (1 + x) = b * b ^ x := by
        rw [Real.rpow_add hb, Real.rpow_one]
      rw [hb1]
      have hbm : b - ω ≠ 0 := sub_ne_zero.mpr hbw
      have hbp : b + ω ≠ 0 := by linarith
      have hbx : b ^ x ≠ 0 := (Real.rpow_pos_of_pos hb x).ne'
      have hb0 : b ≠ 0 := hb.ne'
      have hsq : b ^ 2 - ω ^ 2 = (b - ω) * (b + ω) := by ring
      rw [hsq]
      field_simp
      ring
    -- Rescaling lemma: ∫ b in u..v, 2 * kappa / ((b^2 - ω^2) * b^x) = (2 * kappa / ω^(1+x)) * ∫ y in (u/ω)..(v/ω), ...
    have hscale : ∀ u v : ℝ, 0 < u → u ≤ v →
        (∫ b in u..v, 2 * kappa / ((b ^ 2 - ω ^ 2) * b ^ x)) =
          (2 * kappa / ω ^ (1 + x)) * ∫ y in (u / ω)..(v / ω), 1 / ((y ^ 2 - 1) * y ^ x) := by
      intro u v hu huv
      have hmul := intervalIntegral.integral_comp_mul_left
        (f := fun b : ℝ => 2 * kappa / ((b ^ 2 - ω ^ 2) * b ^ x)) (a := u / ω) (b := v / ω) hω.ne'
      rw [mul_div_cancel₀ u hω.ne', mul_div_cancel₀ v hω.ne'] at hmul
      -- hmul : ∫ x in u/ω..v/ω, f (ω * x) = ω⁻¹ * ∫ x in u..v, f x
      have heq_f : ∫ y in (u / ω)..(v / ω), 2 * kappa / (((ω * y) ^ 2 - ω ^ 2) * (ω * y) ^ x) =
          ω⁻¹ * ((2 * kappa / ω ^ (1 + x)) * ∫ y in (u / ω)..(v / ω), 1 / ((y ^ 2 - 1) * y ^ x)) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [Set.uIcc_of_le (div_le_div_of_nonneg_right huv hω.le)] at hy
        have hy_pos : 0 < y := lt_of_lt_of_le (div_pos hu hω) hy.1
        rw [Real.mul_rpow hω.le hy_pos.le]
        have hω1x : ω ^ (1 + x) = ω * ω ^ x := by
          rw [Real.rpow_add hω, Real.rpow_one]
        rw [hω1x]
        have hω0 : ω ≠ 0 := hω.ne'
        have hωx : ω ^ x ≠ 0 := (Real.rpow_pos_of_pos hω x).ne'
        have hpow2 : (ω * y) ^ 2 - ω ^ 2 = ω ^ 2 * (y ^ 2 - 1) := by ring
        rw [hpow2]
        by_cases hy1 : y ^ 2 - 1 = 0
        · simp [hy1]
        · have hyx : y ^ x ≠ 0 := (Real.rpow_pos_of_pos hy_pos x).ne'
          field_simp
      rw [heq_f] at hmul
      exact mul_left_cancel₀ (inv_ne_zero hω.ne') hmul.symm
    -- Combine on [δ, ω - δ]
    have hpiece1 : (∫ a in δ..(ω - δ), f a / (a - ω)) + (∫ b in δ..(ω - δ), f b / (b + ω)) =
        (2 * kappa / ω ^ (1 + x)) * ∫ y in (δ / ω)..(1 - δ / ω), 1 / ((y ^ 2 - 1) * y ^ x) := by
      have hi_m : IntervalIntegrable (fun a : ℝ => f a / (a - ω)) volume δ (ω - δ) :=
        (hcont_seg δ (ω - δ) (by linarith) (fun h => by linarith [h.1]) (fun h => by linarith [h.2])).intervalIntegrable_of_Icc (by linarith)
      have hi_p : IntervalIntegrable (fun b : ℝ => f b / (b + ω)) volume δ (ω - δ) :=
        hcont_plus δ (ω - δ) hδ0 (by linarith)
      rw [← intervalIntegral.integral_add hi_m hi_p]
      have hcongr : ∫ b in δ..(ω - δ), (f b / (b - ω) + f b / (b + ω)) =
          ∫ b in δ..(ω - δ), 2 * kappa / ((b ^ 2 - ω ^ 2) * b ^ x) := by
        refine intervalIntegral.integral_congr fun b hb => ?_
        rw [Set.uIcc_of_le (by linarith)] at hb
        exact hcomb_eq b (lt_of_lt_of_le hδ0 hb.1) (by linarith [hb.2])
      rw [hcongr, hscale δ (ω - δ) hδ0 (by linarith)]
      have hbd : (ω - δ) / ω = 1 - δ / ω := by field_simp
      rw [hbd]
    -- Combine on [ω + δ, 1/δ]
    have hpiece2 : (∫ a in (ω + δ)..(1 / δ), f a / (a - ω)) + (∫ b in (ω + δ)..(1 / δ), f b / (b + ω)) =
        (2 * kappa / ω ^ (1 + x)) * ∫ y in (1 + δ / ω)..(1 / (ω * δ)), 1 / ((y ^ 2 - 1) * y ^ x) := by
      have hi_m : IntervalIntegrable (fun a : ℝ => f a / (a - ω)) volume (ω + δ) (1 / δ) :=
        (hcont_seg (ω + δ) (1 / δ) (by linarith) (fun h => by linarith [h.1]) (fun h => by linarith [h.1])).intervalIntegrable_of_Icc (by linarith)
      have hi_p : IntervalIntegrable (fun b : ℝ => f b / (b + ω)) volume (ω + δ) (1 / δ) :=
        hcont_plus (ω + δ) (1 / δ) (by linarith) (by linarith)
      rw [← intervalIntegral.integral_add hi_m hi_p]
      have hcongr : ∫ b in (ω + δ)..(1 / δ), (f b / (b - ω) + f b / (b + ω)) =
          ∫ b in (ω + δ)..(1 / δ), 2 * kappa / ((b ^ 2 - ω ^ 2) * b ^ x) := by
        refine intervalIntegral.integral_congr fun b hb => ?_
        rw [Set.uIcc_of_le (by linarith)] at hb
        exact hcomb_eq b (by linarith [hb.1]) (by linarith [hb.1])
      rw [hcongr, hscale (ω + δ) (1 / δ) (by linarith) (by linarith)]
      have hbd1 : (ω + δ) / ω = 1 + δ / ω := by field_simp
      have hbd2 : (1 / δ) / ω = 1 / (ω * δ) := by field_simp
      rw [hbd1, hbd2]
    -- Split (1 + δ/ω)..(1/(ω*δ)) at ω/δ
    have hsplit_upper : ∫ y in (1 + δ / ω)..(1 / (ω * δ)), 1 / ((y ^ 2 - 1) * y ^ x) =
        (∫ y in (1 + δ / ω)..(ω / δ), 1 / ((y ^ 2 - 1) * y ^ x)) +
        (∫ y in (ω / δ)..(1 / (ω * δ)), 1 / ((y ^ 2 - 1) * y ^ x)) := by
      have hcont_gt1 : ∀ u v : ℝ, 1 < min u v →
          IntervalIntegrable (fun y : ℝ => 1 / ((y ^ 2 - 1) * y ^ x)) volume u v := by
        intro u v huv
        refine ContinuousOn.intervalIntegrable fun y hy => ?_
        have hy1 : 1 < y := by
          rcases le_total u v with h | h
          · rw [Set.uIcc_of_le h] at hy; exact lt_of_lt_of_le huv (le_trans (min_le_left u v) hy.1)
          · rw [Set.uIcc_of_ge h] at hy; exact lt_of_lt_of_le huv (le_trans (min_le_right u v) hy.1)
        have hy_pos : 0 < y := by linarith
        have hden : (y ^ 2 - 1) * y ^ x ≠ 0 :=
          mul_ne_zero (by nlinarith) (Real.rpow_pos_of_pos hy_pos x).ne'
        have hcp : ContinuousAt (fun s : ℝ => s ^ x) y :=
          Real.continuousAt_rpow_const y x (Or.inl hy_pos.ne')
        exact (continuousAt_const.div (((continuousAt_id.pow 2).sub continuousAt_const).mul hcp) hden).continuousWithinAt
      have h1_lt_a : 1 < 1 + δ / ω := by linarith [div_pos hδ0 hω]
      have h1_lt_b : 1 < ω / δ := by rw [one_lt_div hδ0]; linarith
      have h1_lt_c : 1 < 1 / (ω * δ) := by
        rw [one_lt_div (by positivity)]
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ω)).mp hδ2
        linarith
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hcont_gt1 _ _ (lt_min h1_lt_a h1_lt_b))
        (hcont_gt1 _ _ (lt_min h1_lt_b h1_lt_c))).symm
    -- Put it all together!
    unfold hilbertTrunc kernelTrunc
    rw [hset_int, hneg_int, hplus_split]
    have hrearr :
        ((∫ b in δ..(ω - δ), f b / (b + ω)) + (∫ b in (ω - δ)..(ω + δ), f b / (b + ω)) +
            ∫ b in (ω + δ)..(1 / δ), f b / (b + ω)) +
          (∫ a in δ..(ω - δ), f a / (a - ω)) +
          ∫ a in (ω + δ)..(1 / δ), f a / (a - ω) =
        ((∫ a in δ..(ω - δ), f a / (a - ω)) + ∫ b in δ..(ω - δ), f b / (b + ω)) +
        ((∫ a in (ω + δ)..(1 / δ), f a / (a - ω)) + ∫ b in (ω + δ)..(1 / δ), f b / (b + ω)) +
        ∫ b in (ω - δ)..(ω + δ), f b / (b + ω) := by ring
    rw [hrearr, hpiece1, hpiece2, hsplit_upper]
    have hinv_dw : 1 / (δ / ω) = ω / δ := one_div_div δ ω
    rw [hinv_dw]
    ring
