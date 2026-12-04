-- Prove2me | solution 2 for Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T19:52:29.458812+00:00
-- url     : https://prove2.me/submissions/30914107-a5bd-41e0-9bab-0d986f75051a

import Mathlib
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_ab.hex_91.Def_Kyprianou_Ch08_StageCFoundation_E
import Theorems.hex_de.hex_92.Thm_Kyprianou_Ch08_StageB_source_result8_6_zero_discount_v3
import Theorems.hex_9c.hex_5e.Thm_Kyprianou_Ch08_StageB_source_result8_6_zero_discount_v3_bv_slope
import Theorems.hex_e5.hex_27.Thm_Kyprianou_Ch08_StageB_source_result8_6_zero_discount_v3_unbounded_triplet_eq
import Theorems.hex_46.hex_e5.Thm_Kyprianou_Ch08_StageB_source_result8_6_zero_discount_v3_unbounded_superlinear
import Theorems.hex_a1.hex_be.Thm_Kyprianou_Ch08_StageB_source_result8_6_zero_discount_v3_exponent_atTop
import Theorems.hex_98.hex_cc.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_tauberian_v2_finite
import Theorems.hex_b9.hex_ba.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_tauberian_v2_div
import Theorems.hex_8a.hex_dc.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_tauberian_v2_div_nb
import Theorems.hex_2e.hex_2f.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_tauberian_v2_div_bv
import Theorems.hex_c7.hex_00.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_initialValue_v2
import Theorems.hex_f6.hex_4a.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_jumpRemainder
import Theorems.hex_6b.hex_12.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_bvSecondOrder
import Theorems.hex_14.hex_c4.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_bvSecondOrderTop
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08
open scoped NNReal ENNReal

theorem solution : Kyprianou.Ch08.StageB.exercise8_5_ii_v3 := by
  intro Ω _mΩ P _hP D ψ W hψ hW q hq
  set ν := D.triplet.levyMeasure with hνdef
  set a := D.triplet.drift with hadef
  set σ := D.gaussianCoefficient with hσdef
  obtain ⟨hPhi, _hWneg, hWnn, hWcont, hWmono, hLap⟩ := hW q hq
  have hPhi0 : 0 ≤ Phi ψ q := hPhi.2.1.1
  have hLap' : ∀ β : ℝ, Phi ψ q < β →
      IntegrableOn (fun x : ℝ => Real.exp (-β * x) * W q x) (Set.Ioi (0 : ℝ)) volume ∧
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-β * x) * W q x ∂volume) = (ψ β - q)⁻¹ :=
    fun β hβ => hLap β (le_trans hPhi0 hβ.le) hβ
  -- the compensated jump integral is o(β^2)
  have hC3 : Tendsto (fun β : ℝ => (∫ y in Set.Iio (0 : ℝ),
        (Real.exp (β * y) - 1 - (if -1 < y then β * y else 0)) ∂ν) / β ^ 2)
      atTop (𝓝 0) :=
    Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_jumpRemainder ν D.negativeJumps
      D.triplet.levyMeasure_isLevyMeasure.2
  -- ψ β / β^2 → σ^2 / 2, from the triplet identity
  have hψ2 : Tendsto (fun β : ℝ => ψ β / β ^ 2) atTop (𝓝 (σ ^ 2 / 2)) := by
    have hcongr : ∀ᶠ β in atTop, ψ β / β ^ 2
        = a / β + σ ^ 2 / 2 + (∫ y in Set.Iio (0 : ℝ),
            (Real.exp (β * y) - 1 - (if -1 < y then β * y else 0)) ∂ν) / β ^ 2 := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
      have hβ0 : (0 : ℝ) < β := by linarith
      have h := Kyprianou.Ch08.StageB.source_result8_6_zero_discount_v3_unbounded_triplet_eq
        P D ψ hψ β hβ0
      have hJ : ∫ y in Set.Iio (0 : ℝ),
            (Real.exp (β * y) - 1 - (if -1 < y then β * y else 0)) / β ∂ν
          = (∫ y in Set.Iio (0 : ℝ),
            (Real.exp (β * y) - 1 - (if -1 < y then β * y else 0)) ∂ν) / β := by
        simp only [div_eq_mul_inv, MeasureTheory.integral_mul_const]
      rw [hJ] at h
      have h2 : ψ β / β ^ 2 = (ψ β / β) / β := by
        rw [pow_two, div_div]
      rw [h2, h]
      field_simp
      ring
    have hlim : Tendsto (fun β : ℝ => a / β + σ ^ 2 / 2
        + (∫ y in Set.Iio (0 : ℝ),
            (Real.exp (β * y) - 1 - (if -1 < y then β * y else 0)) ∂ν) / β ^ 2)
        atTop (𝓝 (0 + σ ^ 2 / 2 + 0)) :=
      ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds).add hC3
    have hcongr' : (fun β : ℝ => ψ β / β ^ 2) =ᶠ[atTop]
        (fun β : ℝ => a / β + σ ^ 2 / 2 + (∫ y in Set.Iio (0 : ℝ),
            (Real.exp (β * y) - 1 - (if -1 < y then β * y else 0)) ∂ν) / β ^ 2) :=
      hcongr
    exact Tendsto.congr' hcongr'.symm (by simpa using hlim)
  refine ⟨fun hNBV => ⟨?_, ?_⟩, fun hBV => ?_⟩
  · -- ¬BV, σ^2 > 0 : slope 2 / σ^2
    intro hσ2
    have hψtop : Tendsto (fun β : ℝ => ψ β / β) atTop atTop := by
      refine tendsto_atTop.2 (fun C => ?_)
      obtain ⟨β, _hβ1, hβ⟩ :=
        Kyprianou.Ch08.StageB.source_result8_6_zero_discount_v3_unbounded_superlinear
          P D ψ hψ hNBV C
      exact eventually_atTop.2 ⟨β, fun θ hθ => le_of_lt (hβ θ hθ)⟩
    have hβG0 : Tendsto (fun β : ℝ => β * (ψ β - q)⁻¹) atTop (𝓝 0) := by
      have hden : Tendsto (fun β : ℝ => ψ β / β - q / β) atTop atTop := by
        refine tendsto_atTop.2 (fun C => ?_)
        have h1 : ∀ᶠ β in atTop, C + 1 ≤ ψ β / β := tendsto_atTop.1 hψtop (C + 1)
        filter_upwards [h1, eventually_ge_atTop (max q 1)] with β h1β h2β
        have hβ0 : (0 : ℝ) < β := by
          have := le_trans (le_max_right q 1) h2β
          linarith
        have hqβ : q / β ≤ 1 :=
          (div_le_one hβ0).2 (le_trans (le_max_left q 1) h2β)
        linarith
      have hinv := hden.inv_tendsto_atTop
      refine Tendsto.congr' ?_ hinv
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
      have hβ0 : (0 : ℝ) < β := by linarith
      have e1 : ψ β / β - q / β = (ψ β - q) / β := by
        rw [sub_div]
      show (ψ β / β - q / β)⁻¹ = β * (ψ β - q)⁻¹
      rw [e1, inv_div, div_eq_mul_inv]
    have hW0 : W q 0 = 0 :=
      Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_initialValue_v2 (W q) (Phi ψ q)
        (fun β => (ψ β - q)⁻¹) 0 hWnn hWcont hWmono hLap' hβG0
    have hR : Tendsto (fun β : ℝ => β ^ 2 * (ψ β - q)⁻¹ - β * W q 0)
        atTop (𝓝 (2 / σ ^ 2)) := by
      rw [hW0]
      simp only [mul_zero, sub_zero]
      have hden : Tendsto (fun β : ℝ => ψ β / β ^ 2 - q / β ^ 2) atTop (𝓝 (σ ^ 2 / 2)) := by
        have h := hψ2.sub
          ((tendsto_const_nhds (x := q)).div_atTop (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)))
        simpa using h
      have hσ2ne : σ ^ 2 ≠ 0 := ne_of_gt hσ2
      have hval : (σ ^ 2 / 2)⁻¹ = 2 / σ ^ 2 := by field_simp
      have hinv := hden.inv₀ (by
        have : (0 : ℝ) < σ ^ 2 / 2 := by linarith
        exact ne_of_gt this)
      rw [hval] at hinv
      refine Tendsto.congr' ?_ hinv
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
      have e1 : ψ β / β ^ 2 - q / β ^ 2 = (ψ β - q) / β ^ 2 := by
        rw [sub_div]
      rw [e1, inv_div, div_eq_mul_inv]
    have hER : Tendsto (fun β : ℝ => ((β ^ 2 * (ψ β - q)⁻¹ - β * W q 0 : ℝ) : EReal))
        atTop (𝓝 ((2 / σ ^ 2 : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp hR
    exact Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_tauberian_v2_finite (W q) (Phi ψ q)
      (fun β => (ψ β - q)⁻¹) (2 / σ ^ 2) hWnn hWcont hWmono hLap' hR
  · -- ¬BV, σ = 0 : slope ⊤
    intro hσ0
    have hψtop : Tendsto (fun β : ℝ => ψ β / β) atTop atTop := by
      refine tendsto_atTop.2 (fun C => ?_)
      obtain ⟨β, _hβ1, hβ⟩ :=
        Kyprianou.Ch08.StageB.source_result8_6_zero_discount_v3_unbounded_superlinear
          P D ψ hψ hNBV C
      exact eventually_atTop.2 ⟨β, fun θ hθ => le_of_lt (hβ θ hθ)⟩
    have hβG0 : Tendsto (fun β : ℝ => β * (ψ β - q)⁻¹) atTop (𝓝 0) := by
      have hden : Tendsto (fun β : ℝ => ψ β / β - q / β) atTop atTop := by
        refine tendsto_atTop.2 (fun C => ?_)
        have h1 : ∀ᶠ β in atTop, C + 1 ≤ ψ β / β := tendsto_atTop.1 hψtop (C + 1)
        filter_upwards [h1, eventually_ge_atTop (max q 1)] with β h1β h2β
        have hβ0 : (0 : ℝ) < β := by
          have := le_trans (le_max_right q 1) h2β
          linarith
        have hqβ : q / β ≤ 1 :=
          (div_le_one hβ0).2 (le_trans (le_max_left q 1) h2β)
        linarith
      have hinv := hden.inv_tendsto_atTop
      refine Tendsto.congr' ?_ hinv
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
      have hβ0 : (0 : ℝ) < β := by linarith
      have e1 : ψ β / β - q / β = (ψ β - q) / β := by
        rw [sub_div]
      show (ψ β / β - q / β)⁻¹ = β * (ψ β - q)⁻¹
      rw [e1, inv_div, div_eq_mul_inv]
    have hW0 : W q 0 = 0 :=
      Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_initialValue_v2 (W q) (Phi ψ q)
        (fun β => (ψ β - q)⁻¹) 0 hWnn hWcont hWmono hLap' hβG0
    have hψ2' : Tendsto (fun β : ℝ => ψ β / β ^ 2) atTop (𝓝 0) := by
      simpa [hσ0] using hψ2
    have hlim0 : Tendsto (fun β : ℝ => (ψ β - q) / β ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun β : ℝ => ψ β / β ^ 2 - q / β ^ 2) atTop (𝓝 0) := by
        have h := hψ2'.sub
          ((tendsto_const_nhds (x := q)).div_atTop (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)))
        simpa using h
      refine Tendsto.congr' ?_ h1
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with β _hβ
      rw [sub_div]
    have hpos : ∀ᶠ β in atTop, (0 : ℝ) < (ψ β - q) / β ^ 2 ∧ (1 : ℝ) ≤ β := by
      have hψat := Kyprianou.Ch08.StageB.source_result8_6_zero_discount_v3_exponent_atTop
        Ω P D ψ hψ
      filter_upwards [hψat.eventually (eventually_ge_atTop (q + 1)),
        eventually_ge_atTop (1 : ℝ)] with β h1 h2
      have hβ0 : (0 : ℝ) < β := by linarith
      exact ⟨div_pos (by linarith) (pow_pos hβ0 2), h2⟩
    have hRtop' : Tendsto (fun β : ℝ => β ^ 2 / (ψ β - q)) atTop atTop := by
      refine tendsto_atTop.2 (fun M => ?_)
      by_cases hM : M ≤ 0
      · filter_upwards [hpos] with β hβ
        have hβ0 : (0 : ℝ) < β := by linarith [hβ.2]
        have hψq : (0 : ℝ) < ψ β - q := by
          have h3 : (ψ β - q) = ((ψ β - q) / β ^ 2) * β ^ 2 :=
            (div_mul_cancel₀ _ (pow_ne_zero 2 hβ0.ne')).symm
          rw [h3]
          exact mul_pos hβ.1 (pow_pos hβ0 2)
        exact le_trans hM (le_of_lt (div_pos (pow_pos hβ0 2) hψq))
      · have hM0 : (0 : ℝ) < M := not_le.1 hM
        obtain ⟨B, hB⟩ := Metric.tendsto_atTop.1 hlim0 (1 / (M + 1))
          (div_pos one_pos (by linarith [hM0] : (0 : ℝ) < M + 1))
        filter_upwards [eventually_ge_atTop B, hpos] with β hBβ hβ
        have hβ0 : (0 : ℝ) < β := by linarith [hβ.2]
        have hdist := hB β hBβ
        rw [Real.dist_eq, sub_zero, abs_of_pos hβ.1] at hdist
        have e1 : β ^ 2 / (ψ β - q) = ((ψ β - q) / β ^ 2)⁻¹ := by
          rw [inv_div]
        rw [e1]
        have h2 : ((1 : ℝ) / (M + 1))⁻¹ < ((ψ β - q) / β ^ 2)⁻¹ :=
          (inv_lt_inv₀ (div_pos one_pos (by linarith [hM0] : (0 : ℝ) < M + 1)) hβ.1).2 hdist
        have h3 : ((1 : ℝ) / (M + 1))⁻¹ = M + 1 := by
          rw [one_div, inv_inv]
        linarith
    have hRtop : Tendsto (fun β : ℝ => β ^ 2 * (ψ β - q)⁻¹) atTop atTop := by
      refine Tendsto.congr' ?_ hRtop'
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with β _hβ
      rw [div_eq_mul_inv]
    have hER : Tendsto (fun β : ℝ => ((β ^ 2 * (ψ β - q)⁻¹ - β * W q 0 : ℝ) : EReal))
        atTop (𝓝 (⊤ : EReal)) := by
      have hRt : Tendsto (fun β : ℝ => β ^ 2 * (ψ β - q)⁻¹ - β * W q 0)
          atTop atTop := by
        rw [hW0]
        simpa using hRtop
      exact EReal.tendsto_coe_atTop.comp hRt
    exact Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_tauberian_v2_div (W q) (Phi ψ q)
      (fun β => (ψ β - q)⁻¹) hWnn hWcont hWmono hLap'
      (Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_tauberian_v2_div_nb Ω P D ψ W hψ hW q hq hNBV hσ0)
  · -- BV branch: shared setup, then the two mass cases
    set d := bvDrift (-a) ν with hddef
    have hd : 0 < d := ((Kyprianou.Ch08.StageB.source_result8_6_zero_discount_v3
      Ω P D ψ W hψ hW).2 hBV).1
    have hψβ : Tendsto (fun β => ψ β / β) atTop (𝓝 d) :=
      Kyprianou.Ch08.StageB.source_result8_6_zero_discount_v3_bv_slope Ω P D ψ hψ hBV
    have hW0 : W q 0 = d⁻¹ := by
      have hβGd : Tendsto (fun β => β * (ψ β - q)⁻¹) atTop (𝓝 d⁻¹) := by
        have hden : Tendsto (fun β => ψ β / β - q / β) atTop (𝓝 d) := by
          have h := hψβ.sub ((tendsto_const_nhds (x := q)).div_atTop tendsto_id)
          simpa using h
        have hinv := hden.inv₀ (ne_of_gt hd)
        refine Tendsto.congr' ?_ hinv
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with β _hβ
        have e1 : ψ β / β - q / β = (ψ β - q) / β := by
          rw [sub_div]
        rw [e1, inv_div, div_eq_mul_inv]
      exact Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_initialValue_v2 (W q) (Phi ψ q)
        (fun β => (ψ β - q)⁻¹) d⁻¹ hWnn hWcont hWmono hLap' hβGd
    have hAbsInt : IntegrableOn (fun y : ℝ => |y|) (Set.Ioo (-1) 0) ν := by
      refine ⟨measurable_id.abs.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun y => abs_nonneg y))]
      exact hBV.2
    have hIic_fin : ν (Set.Iic (-1 : ℝ)) < ⊤ := by
      have h1 : ν (Set.Iic (-1 : ℝ))
          = ∫⁻ y in Set.Iic (-1 : ℝ), ENNReal.ofReal (min 1 (y ^ 2)) ∂ν := by
        rw [← MeasureTheory.setLIntegral_one (Set.Iic (-1 : ℝ))]
        refine setLIntegral_congr_fun measurableSet_Iic (fun y hy => ?_)
        have hy2 : (1 : ℝ) ≤ y ^ 2 := by
          have hy' : y ≤ -1 := hy
          have h3 : (1 : ℝ) ≤ |y| := le_abs.2 (Or.inr (by linarith [hy']))
          calc (1 : ℝ) = 1 ^ 2 := by norm_num
            _ ≤ |y| ^ 2 := pow_le_pow_left₀ (by norm_num) h3 2
            _ = y ^ 2 := sq_abs y
        simp [min_eq_left hy2]
      rw [h1]
      exact lt_of_le_of_lt (setLIntegral_le_lintegral _ _)
        D.triplet.levyMeasure_isLevyMeasure.2
    have hψid : ∀ β : ℝ, 0 < β → ψ β
        = d * β + ∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν := by
      intro β hβ
      have hσ0 : σ = 0 := hBV.1
      set s : ℝ := ∫ y in Set.Ioo (-1) 0, y ∂ν with hsdef
      have hd_eq : d = a - s := by
        rw [hddef]
        show -(-a) - ∫ y in Set.Ioo (-1 : ℝ) 0, y ∂ν = a - s
        rw [← hsdef, neg_neg]
      have hIntExpIoo : IntegrableOn (fun y => Real.exp (β * y) - 1) (Set.Ioo (-1) 0) ν := by
        refine MeasureTheory.Integrable.mono' (hAbsInt.const_mul β)
          ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).sub
            measurable_const).aestronglyMeasurable ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with y hy
        have hy0 : y ≤ 0 := hy.2.le
        have h1 : β * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ.le hy0
        have h2 : Real.exp (β * y) ≤ 1 := Real.exp_le_one_iff.2 h1
        have h4 : β * y + 1 ≤ Real.exp (β * y) := Real.add_one_le_exp (β * y)
        have hnorm : ‖Real.exp (β * y) - 1‖ = 1 - Real.exp (β * y) := by
          rw [Real.norm_eq_abs, abs_of_nonpos (by linarith : Real.exp (β * y) - 1 ≤ 0)]
          ring
        rw [hnorm, show β * |y| = -(β * y) from by rw [abs_of_nonpos hy0]; ring]
        linarith
      have hIntExpIic : IntegrableOn (fun y => Real.exp (β * y) - 1) (Set.Iic (-1)) ν := by
        have hfin : IsFiniteMeasure (ν.restrict (Set.Iic (-1 : ℝ))) :=
          ⟨by rwa [Measure.restrict_apply_univ]⟩
        refine MeasureTheory.Integrable.of_bound
          ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).sub
            measurable_const).aestronglyMeasurable 1 ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Iic] with y hy
        have h1 : β * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ.le (by have hy' : y ≤ -1 := hy; linarith [hy'])
        have h2 : Real.exp (β * y) ≤ 1 := Real.exp_le_one_iff.2 h1
        have h3 : 0 < Real.exp (β * y) := Real.exp_pos _
        rw [Real.norm_eq_abs, abs_of_nonpos (by linarith : Real.exp (β * y) - 1 ≤ 0)]
        linarith
      have hIntExpIio : IntegrableOn (fun y => Real.exp (β * y) - 1) (Set.Iio (0 : ℝ)) ν := by
        have h := hIntExpIic.union hIntExpIoo
        rwa [Set.Iic_union_Ioo_eq_Iio (by norm_num : (-1 : ℝ) < 0)] at h
      have hIntβy : IntegrableOn (fun y => β * y) (Set.Ioo (-1) 0) ν := by
        refine MeasureTheory.Integrable.mono' (hAbsInt.const_mul β)
          (measurable_const.mul measurable_id).aestronglyMeasurable ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with y _hy
        have e1 : ‖β * y‖ = β * |y| := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hβ.le]
        exact le_of_eq e1
      have hIntIfIoo : IntegrableOn (fun y => if -1 < y then β * y else 0)
          (Set.Ioo (-1) 0) ν := by
        refine hIntβy.congr_fun_ae ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with y hy
        rw [if_pos hy.1]
      have hIntIfIic : IntegrableOn (fun y => if -1 < y then β * y else 0)
          (Set.Iic (-1)) ν := by
        refine (integrableOn_const (μ := ν) (s := Set.Iic (-1 : ℝ)) (C := (0 : ℝ))
          (hs := ne_of_lt hIic_fin)).congr_fun_ae ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Iic] with y hy
        rw [if_neg (not_lt.2 hy)]
      have hIntIfIio : IntegrableOn (fun y => if -1 < y then β * y else 0)
          (Set.Iio (0 : ℝ)) ν := by
        have h := hIntIfIic.union hIntIfIoo
        rwa [Set.Iic_union_Ioo_eq_Iio (by norm_num : (-1 : ℝ) < 0)] at h
      have hIntF : IntegrableOn
          (fun y => Real.exp (β * y) - 1 - (if -1 < y then β * y else 0))
          (Set.Iio (0 : ℝ)) ν := hIntExpIio.sub hIntIfIio
      have hJsplit : ∫ y in Set.Iio (0 : ℝ),
            (Real.exp (β * y) - 1 - (if -1 < y then β * y else 0)) ∂ν
          = (∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν) - β * s := by
        have hsplitF : ∫ y in Set.Iio (0 : ℝ),
              (Real.exp (β * y) - 1 - (if -1 < y then β * y else 0)) ∂ν
            = ∫ y in Set.Iic (-1),
                (Real.exp (β * y) - 1 - (if -1 < y then β * y else 0)) ∂ν
              + ∫ y in Set.Ioo (-1) 0,
                (Real.exp (β * y) - 1 - (if -1 < y then β * y else 0)) ∂ν := by
          have h := MeasureTheory.setIntegral_union
            (Set.disjoint_left.2 (fun y hy1 hy2 => (not_lt.2 hy1) hy2.1))
            measurableSet_Ioo
            (hIntF.mono_set (fun y hy => lt_of_le_of_lt hy (by norm_num : (-1 : ℝ) < 0)))
            (hIntF.mono_set (fun y hy => hy.2))
          have hunion : Set.Iio (0 : ℝ) = Set.Iic (-1) ∪ Set.Ioo (-1) 0 :=
            (Set.Iic_union_Ioo_eq_Iio (by norm_num : (-1 : ℝ) < 0)).symm
          rw [hunion]
          exact h
        have hIic_eq : ∫ y in Set.Iic (-1),
              (Real.exp (β * y) - 1 - (if -1 < y then β * y else 0)) ∂ν
            = ∫ y in Set.Iic (-1), (Real.exp (β * y) - 1) ∂ν := by
          refine setIntegral_congr_fun measurableSet_Iic (fun y hy => ?_)
          rw [if_neg (not_lt.2 hy), sub_zero]
        have hIoo_eq : ∫ y in Set.Ioo (-1) 0,
              (Real.exp (β * y) - 1 - (if -1 < y then β * y else 0)) ∂ν
            = (∫ y in Set.Ioo (-1) 0, (Real.exp (β * y) - 1) ∂ν) - β * s := by
          have h1 : ∫ y in Set.Ioo (-1) 0,
                (Real.exp (β * y) - 1 - (if -1 < y then β * y else 0)) ∂ν
              = ∫ y in Set.Ioo (-1) 0, ((Real.exp (β * y) - 1) - β * y) ∂ν := by
            refine setIntegral_congr_fun measurableSet_Ioo (fun y hy => ?_)
            rw [if_pos hy.1]
          rw [h1, integral_sub hIntExpIoo hIntβy, MeasureTheory.integral_const_mul]
        have hExp_split : ∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν
            = ∫ y in Set.Iic (-1), (Real.exp (β * y) - 1) ∂ν
              + ∫ y in Set.Ioo (-1) 0, (Real.exp (β * y) - 1) ∂ν := by
          have h := MeasureTheory.setIntegral_union
            (Set.disjoint_left.2 (fun y hy1 hy2 => (not_lt.2 hy1) hy2.1))
            measurableSet_Ioo hIntExpIic hIntExpIoo
          have hunion : Set.Iio (0 : ℝ) = Set.Iic (-1) ∪ Set.Ioo (-1) 0 :=
            (Set.Iic_union_Ioo_eq_Iio (by norm_num : (-1 : ℝ) < 0)).symm
          rw [hunion]
          exact h
        rw [hsplitF, hIic_eq, hIoo_eq, hExp_split]
        ring
      have h := Kyprianou.Ch08.StageB.source_result8_6_zero_discount_v3_unbounded_triplet_eq
        P D ψ hψ β hβ
      have hJ : ∫ y in Set.Iio (0 : ℝ),
            (Real.exp (β * y) - 1 - (if -1 < y then β * y else 0)) / β ∂ν
          = (∫ y in Set.Iio (0 : ℝ),
            (Real.exp (β * y) - 1 - (if -1 < y then β * y else 0)) ∂ν) / β := by
        simp only [div_eq_mul_inv, MeasureTheory.integral_mul_const]
      have h' : ψ β / β = a + (∫ y in Set.Iio (0 : ℝ),
          (Real.exp (β * y) - 1 - (if -1 < y then β * y else 0)) ∂ν) / β := by
        rw [hJ] at h
        have e1 : D.gaussianCoefficient = 0 := hσ0
        rw [e1] at h
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
          add_zero, zero_div] at h
        rw [← hadef] at h
        exact h
      have hψβeq : ψ β = β * (a + (∫ y in Set.Iio (0 : ℝ),
          (Real.exp (β * y) - 1 - (if -1 < y then β * y else 0)) ∂ν) / β) := by
        have h1 : ψ β = (ψ β / β) * β := (div_mul_cancel₀ _ hβ.ne').symm
        rw [h1, h']
        ring
      rw [hψβeq, hJsplit, hd_eq]
      have e : β * (a + (∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν - β * s) / β)
          = β * a + (∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν - β * s) := by
        rw [mul_add, mul_div_cancel₀ _ hβ.ne']
      rw [e]
      ring
    have hform : ∀ᶠ β in atTop, β ^ 2 * (ψ β - q)⁻¹ - β * d⁻¹
        = (q - ∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν)
          / (d * (ψ β / β - q / β)) := by
      have hψq : ∀ᶠ β in atTop, (0 : ℝ) < ψ β - q := by
        obtain ⟨B, hB⟩ := Metric.tendsto_atTop.1 hψβ (d / 2) (by linarith [hd])
        have hq0 : Tendsto (fun β : ℝ => q / β) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        obtain ⟨B2, hB2⟩ := Metric.tendsto_atTop.1 hq0 (d / 4) (by linarith [hd])
        filter_upwards [eventually_ge_atTop (max B B2), eventually_ge_atTop (1 : ℝ)]
          with β hβ hβ1
        have hβ0 : (0 : ℝ) < β := by linarith
        have h1 : dist (ψ β / β) d < d / 2 := hB β (le_trans (le_max_left _ _) hβ)
        have h2 : dist (q / β) 0 < d / 4 := hB2 β (le_trans (le_max_right _ _) hβ)
        rw [Real.dist_eq] at h1 h2
        have h3 : d / 2 < ψ β / β := by
          have h := abs_lt.1 h1
          linarith
        have h4 : q / β < d / 4 := by
          rw [sub_zero] at h2
          have h := abs_lt.1 h2
          linarith
        have h5 : (0 : ℝ) < ψ β / β - q / β := by linarith
        have h6 : ψ β - q = β * (ψ β / β - q / β) := by
          rw [mul_sub, mul_div_cancel₀ _ hβ0.ne', mul_div_cancel₀ _ hβ0.ne']
        rw [h6]
        exact mul_pos hβ0 h5
      filter_upwards [hψq, eventually_ge_atTop (1 : ℝ)] with β hβq hβ1
      have hβ0 : (0 : ℝ) < β := by linarith
      have hid := hψid β hβ0
      have hrw : ψ β - q
          = d * β + (∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν) - q := by
        rw [hid]
      have hne : d * β + (∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν) - q ≠ 0 := by
        rw [← hrw]
        exact ne_of_gt hβq
      have e1 : ψ β / β - q / β
          = (d * β + (∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν) - q) / β := by
        have e0 : ψ β / β
            = (d * β + (∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν)) / β := by
          rw [hid]
        rw [e0, ← sub_div]
      rw [hrw, e1, ← mul_div_assoc, div_div_eq_mul_div,
        eq_div_iff (mul_ne_zero hd.ne' hne)]
      have g1 : (β ^ 2 * (d * β + (∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν) - q)⁻¹)
          * (d * (d * β + (∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν) - q))
          = β ^ 2 * d := by
        have e : (β ^ 2 * (d * β + (∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν) - q)⁻¹)
            * (d * (d * β + (∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν) - q))
            = (β ^ 2 * d)
              * ((d * β + (∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν) - q)⁻¹
                * (d * β + (∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν) - q)) := by
          ring
        rw [e, inv_mul_cancel₀ hne, mul_one]
      have g2 : (β * d⁻¹)
          * (d * (d * β + (∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν) - q))
          = β * (d * β + (∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν) - q) := by
        have e : (β * d⁻¹)
            * (d * (d * β + (∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν) - q))
            = β * (d * β + (∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν) - q)
              * (d⁻¹ * d) := by
          ring
        rw [e, inv_mul_cancel₀ hd.ne', mul_one]
      rw [sub_mul, g1, g2]
      ring
    have hform' : (fun β => β ^ 2 * (ψ β - q)⁻¹ - β * d⁻¹)
        =ᶠ[atTop] (fun β => (q - ∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν)
          / (d * (ψ β / β - q / β))) := hform
    refine ⟨fun hfin => ?_, fun htop => ?_⟩
    · have hr : Tendsto (fun β => ∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν)
          atTop (𝓝 (-(ν (Set.Iio (0 : ℝ))).toReal)) :=
        Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_bvSecondOrder ν hfin
      have hR : Tendsto (fun β => β ^ 2 * (ψ β - q)⁻¹ - β * W q 0)
          atTop (𝓝 (((ν (Set.Iio (0 : ℝ))).toReal + q) / d ^ 2)) := by
        rw [hW0]
        refine Tendsto.congr' hform'.symm ?_
        have hnum : Tendsto (fun β => q - ∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν)
            atTop (𝓝 (q - (-(ν (Set.Iio (0 : ℝ))).toReal))) :=
          tendsto_const_nhds.sub hr
        have hden : Tendsto (fun β => d * (ψ β / β - q / β)) atTop (𝓝 (d * (d - 0))) := by
          have h := hψβ.sub ((tendsto_const_nhds (x := q)).div_atTop tendsto_id)
          have h' : Tendsto (fun β => ψ β / β - q / β) atTop (𝓝 (d - 0)) := by
            simpa using h
          exact h'.const_mul d
        have hdiv := hnum.div hden (by
          have h : d * (d - 0) = d ^ 2 := by ring
          rw [h]
          exact pow_ne_zero 2 hd.ne')
        have hval : (q - -(ν (Set.Iio (0 : ℝ))).toReal) / (d * (d - 0))
            = ((ν (Set.Iio (0 : ℝ))).toReal + q) / d ^ 2 := by ring
        rwa [hval] at hdiv
      have hER : Tendsto (fun β => ((β ^ 2 * (ψ β - q)⁻¹ - β * W q 0 : ℝ) : EReal))
          atTop (𝓝 ((((ν (Set.Iio (0 : ℝ))).toReal + q) / d ^ 2 : ℝ) : EReal)) :=
        (continuous_coe_real_ereal.tendsto _).comp hR
      exact Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_tauberian_v2_finite (W q) (Phi ψ q)
        (fun β => (ψ β - q)⁻¹) (((ν (Set.Iio (0 : ℝ))).toReal + q) / d ^ 2) hWnn hWcont hWmono hLap' hR
    · have hr : Tendsto (fun β => ∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν)
          atTop atBot :=
        Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_bvSecondOrderTop ν
          D.triplet.levyMeasure_isLevyMeasure.2 hBV.2 htop
      have hRtop : Tendsto (fun β => β ^ 2 * (ψ β - q)⁻¹ - β * W q 0) atTop atTop := by
        rw [hW0]
        refine Tendsto.congr' hform'.symm ?_
        have hnum : Tendsto (fun β => q - ∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν)
            atTop atTop := by
          refine tendsto_atTop.2 (fun M => ?_)
          have h := tendsto_atBot.1 hr (q - M)
          filter_upwards [h] with β hβ
          linarith
        have hden : Tendsto (fun β => d * (ψ β / β - q / β)) atTop (𝓝 (d * d)) := by
          have h1 : Tendsto (fun β => ψ β / β - q / β) atTop (𝓝 (d - 0)) := by
            have h := hψβ.sub ((tendsto_const_nhds (x := q)).div_atTop tendsto_id)
            simpa using h
          have h2 := h1.const_mul d
          simpa using h2
        refine tendsto_atTop.2 (fun M => ?_)
        obtain ⟨B1, hB1⟩ := Metric.tendsto_atTop.1 hden (d * d / 2)
          (by have h := mul_pos hd hd; linarith)
        obtain ⟨B2, hB2⟩ := eventually_atTop.1
          (tendsto_atTop.1 hnum (|M| * (3 * (d * d) / 2) + 1))
        filter_upwards [eventually_ge_atTop (max B1 B2)] with β hβ
        have hdenβ := hB1 β (le_trans (le_max_left _ _) hβ)
        have hnumβ := hB2 β (le_trans (le_max_right _ _) hβ)
        rw [Real.dist_eq] at hdenβ
        have hd2 : (0 : ℝ) < d * d := mul_pos hd hd
        have hdenpos : (0 : ℝ) < d * (ψ β / β - q / β) := by
          have h := abs_lt.1 hdenβ
          linarith
        have hdenle : d * (ψ β / β - q / β) ≤ 3 * (d * d) / 2 := by
          have h := abs_lt.1 hdenβ
          linarith
        rw [le_div_iff₀ hdenpos]
        by_cases hM : (0 : ℝ) < M
        · have h1 : M * (d * (ψ β / β - q / β)) ≤ M * (3 * (d * d) / 2) :=
            mul_le_mul_of_nonneg_left hdenle hM.le
          have h2 : M * (3 * (d * d) / 2)
              ≤ q - ∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν := by
            have h4 : M * (3 * (d * d) / 2) ≤ |M| * (3 * (d * d) / 2) :=
              mul_le_mul_of_nonneg_right (le_abs_self M) (by linarith)
            linarith
          linarith
        · have hMle : M ≤ 0 := not_lt.1 hM
          have h1 : M * (d * (ψ β / β - q / β)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hMle hdenpos.le
          have h2 : (0 : ℝ)
              ≤ q - ∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν := by
            have h5 : (0 : ℝ) ≤ |M| * (3 * (d * d) / 2) :=
              mul_nonneg (abs_nonneg M) (by linarith)
            linarith
          linarith
      have hER : Tendsto (fun β => ((β ^ 2 * (ψ β - q)⁻¹ - β * W q 0 : ℝ) : EReal))
          atTop (𝓝 (⊤ : EReal)) :=
        EReal.tendsto_coe_atTop.comp hRtop
      exact Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_tauberian_v2_div (W q) (Phi ψ q)
        (fun β => (ψ β - q)⁻¹) hWnn hWcont hWmono hLap'
        (Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_tauberian_v2_div_bv Ω P D ψ W hψ hW q hq hBV htop)
