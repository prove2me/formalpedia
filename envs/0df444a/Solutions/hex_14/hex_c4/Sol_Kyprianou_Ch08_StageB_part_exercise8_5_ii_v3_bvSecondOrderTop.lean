-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_bvSecondOrderTop
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T13:15:10.071187+00:00
-- url     : https://prove2.me/submissions/3b8a132a-5df4-4e61-9d37-414fea4e20f6

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

theorem solution :
    ∀ (ν : Measure ℝ),
  (∫⁻ y : ℝ, ENNReal.ofReal (min 1 (y ^ 2)) ∂ν) < ⊤ →
  (∫⁻ y in Set.Ioo (-1 : ℝ) 0, ENNReal.ofReal |y| ∂ν) < ⊤ →
  ν (Set.Iio (0 : ℝ)) = ⊤ →
  Tendsto
    (fun β : ℝ => ∫ y in Set.Iio (0 : ℝ), (Real.exp (β * y) - 1) ∂ν)
    atTop atBot := by
  intro ν hmin hBV hmass
  -- ν (Iic (-1)) is finite, since min 1 (y^2) = 1 there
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
    exact lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hmin
  -- hence ν (Ioo (-1) 0) = ⊤
  have hIoo_top : ν (Set.Ioo (-1) 0) = ⊤ := by
    by_contra hne
    have hfin : ν (Set.Ioo (-1) 0) < ⊤ := lt_top_iff_ne_top.2 hne
    have hsub : ν (Set.Iio (0 : ℝ)) ≤ ν (Set.Iic (-1 : ℝ)) + ν (Set.Ioo (-1) 0) := by
      calc ν (Set.Iio (0 : ℝ)) ≤ ν (Set.Iic (-1 : ℝ) ∪ Set.Ioo (-1) 0) := by
            refine measure_mono (fun y hy => ?_)
            by_cases h : y ≤ -1
            · exact Or.inl h
            · exact Or.inr ⟨not_le.1 h, hy⟩
        _ ≤ ν (Set.Iic (-1 : ℝ)) + ν (Set.Ioo (-1) 0) := measure_union_le _ _
    rw [hmass] at hsub
    exact absurd hsub (not_le.2 (ENNReal.add_lt_top.2 ⟨hIic_fin, hfin⟩))
  -- |y| is integrable on Ioo (-1) 0
  have hAbsInt : IntegrableOn (fun y : ℝ => |y|) (Set.Ioo (-1) 0) ν := by
    refine ⟨measurable_id.abs.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun y => abs_nonneg y))]
    exact hBV
  -- ν (Iic (-1/N)) is finite for every N ≥ 1 (as a real)
  have hIicN_fin : ∀ N : ℝ, 1 ≤ N → ν (Set.Iic (-1 / N)) < ⊤ := by
    intro N hN
    by_contra hcon
    push_neg at hcon
    have htop : ν (Set.Iic (-1 / N)) = ⊤ := eq_top_iff.2 hcon
    have hN0 : (0 : ℝ) < N := by linarith
    have hge : ∫⁻ y in Set.Iic (-1 / N), ENNReal.ofReal (1 / N ^ 2) ∂ν
        ≤ ∫⁻ y in Set.Iic (-1 / N), ENNReal.ofReal (min 1 (y ^ 2)) ∂ν := by
      refine setLIntegral_mono' measurableSet_Iic (fun y hy => ?_)
      have hy2 : (1 : ℝ) / N ^ 2 ≤ y ^ 2 := by
        have h1 : (1 : ℝ) / N ≤ |y| := by
          rw [le_abs]
          refine Or.inr ?_
          have : y ≤ -1 / N := hy
          rw [neg_div] at this
          linarith
        have h2 : ((1 : ℝ) / N) ^ 2 ≤ |y| ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        rw [div_pow, one_pow, sq_abs] at h2
        exact h2
      have hle : (1 : ℝ) / N ^ 2 ≤ min 1 (y ^ 2) :=
        le_min (by rw [div_le_one (by positivity : (0:ℝ) < N ^ 2)]; nlinarith [hN]) hy2
      exact ENNReal.ofReal_le_ofReal hle
    have hval : ∫⁻ y in Set.Iic (-1 / N), ENNReal.ofReal (1 / N ^ 2) ∂ν = ⊤ := by
      rw [setLIntegral_const, htop, ENNReal.mul_top]
      simp [ENNReal.ofReal_eq_zero, div_eq_zero_iff, hN0.ne']
    exact (lt_irrefl (⊤ : ℝ≥0∞))
      (lt_of_le_of_lt (le_trans (le_of_eq hval.symm)
        (le_trans hge (setLIntegral_le_lintegral _ _))) hmin)
  -- the sets B n increase to Ioo (-1) 0
  set B : ℕ → Set ℝ := fun n => Set.Ioo (-1) 0 ∩ Set.Iic (-1 / ((n : ℝ) + 1)) with hB
  have hBmono : Monotone B := by
    intro n m hnm x hx
    refine ⟨hx.1, ?_⟩
    have h1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (n : ℝ) ≤ m := by exact_mod_cast hnm
      linarith
    have e1 : (-1 : ℝ) / ((n : ℝ) + 1) = -(1 / ((n : ℝ) + 1)) := by rw [← neg_div]
    have e2 : (-1 : ℝ) / ((m : ℝ) + 1) = -(1 / ((m : ℝ) + 1)) := by rw [← neg_div]
    have h2 : x ≤ -1 / ((n : ℝ) + 1) := hx.2
    show x ≤ -1 / ((m : ℝ) + 1)
    rw [e1] at h2
    rw [e2]
    linarith
  have hBunion : ⋃ n, B n = Set.Ioo (-1) 0 := by
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset (fun n => Set.inter_subset_left)
    · intro y hy
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < -y by linarith [hy.2])
      refine Set.mem_iUnion.2 ⟨n, ⟨hy, ?_⟩⟩
      show y ≤ -1 / ((n : ℝ) + 1)
      rw [show (-1 : ℝ) / ((n : ℝ) + 1) = -(1 / ((n : ℝ) + 1)) by rw [← neg_div]]
      linarith
  have hBlim : Tendsto (fun n => ν (B n)) atTop (𝓝 (ν (Set.Ioo (-1) 0))) := by
    have h := MeasureTheory.tendsto_measure_iUnion_atTop (μ := ν) hBmono
    rwa [hBunion] at h
  rw [hIoo_top] at hBlim
  -- main estimate
  refine tendsto_atBot.2 (fun M => ?_)
  have hexp1 : Real.exp (-1 : ℝ) < 1 := by
    have h1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
    rw [Real.exp_neg]
    exact inv_lt_one_of_one_lt₀ h1
  have hc : (0 : ℝ) < 1 - Real.exp (-1) := by linarith
  set K : ℝ := (-M + 1) / (1 - Real.exp (-1)) with hK
  have hKc : (1 - Real.exp (-1)) * K = -M + 1 := by
    rw [hK]
    field_simp
  obtain ⟨n, hnK, hnfin⟩ : ∃ n : ℕ, K ≤ (ν (B n)).toReal ∧ ν (B n) < ⊤ := by
    have hmem : Set.Ioi (ENNReal.ofReal K) ∈ 𝓝 (⊤ : ℝ≥0∞) :=
      Ioi_mem_nhds ENNReal.ofReal_lt_top
    obtain ⟨n, hn⟩ := (hBlim.eventually hmem).exists
    refine ⟨n, ?_, ?_⟩
    · have hlt : ENNReal.ofReal K < ν (B n) := hn
      have hfin : ν (B n) ≠ ⊤ := by
        have hsub : B n ⊆ Set.Iic (-1 / ((n : ℝ) + 1)) := Set.inter_subset_right
        exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub)
          (hIicN_fin _ (by have h : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)))
      by_cases hK0 : K < 0
      · exact le_trans hK0.le (ENNReal.toReal_nonneg)
      · have hK0' : (0 : ℝ) ≤ K := not_lt.1 hK0
        calc K = (ENNReal.ofReal K).toReal := (ENNReal.toReal_ofReal hK0').symm
          _ ≤ (ν (B n)).toReal := ENNReal.toReal_mono hfin hlt.le
    · have hsub : B n ⊆ Set.Iic (-1 / ((n : ℝ) + 1)) := Set.inter_subset_right
      exact lt_of_le_of_lt (measure_mono hsub) (hIicN_fin _ (by have h : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith))
  set N : ℝ := (n : ℝ) + 1 with hN
  have hN1 : (1 : ℝ) ≤ N := by simp [hN]
  have hN0 : (0 : ℝ) < N := by linarith
  filter_upwards [eventually_ge_atTop N] with β hβ
  have hβ0 : (0 : ℝ) ≤ β := le_trans hN0.le hβ
  set g : ℝ → ℝ := fun y => Real.exp (β * y) - 1 with hg
  have hgmeas : Measurable g :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).sub measurable_const
  have hgneg : ∀ y : ℝ, y ≤ 0 → g y ≤ 0 := by
    intro y hy
    have h1 : β * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ0 hy
    have h2 : Real.exp (β * y) ≤ 1 := Real.exp_le_one_iff.2 h1
    simp only [hg]
    linarith
  have hgbnd : ∀ y : ℝ, y ≤ -1 → ‖g y‖ ≤ 1 := by
    intro y hy
    have h2 : Real.exp (β * y) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hβ0 (by linarith))
    have h3 : 0 < Real.exp (β * y) := Real.exp_pos _
    simp only [hg, Real.norm_eq_abs, abs_of_nonpos (by linarith : Real.exp (β * y) - 1 ≤ 0)]
    linarith
  have hIntIic : IntegrableOn g (Set.Iic (-1)) ν := by
    have hfin : IsFiniteMeasure (ν.restrict (Set.Iic (-1 : ℝ))) :=
      ⟨by rwa [Measure.restrict_apply_univ]⟩
    refine MeasureTheory.Integrable.of_bound hgmeas.aestronglyMeasurable 1 ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Iic] with y hy
    exact hgbnd y hy
  have hIntBn : IntegrableOn g (B n) ν := by
    have hfin : IsFiniteMeasure (ν.restrict (B n)) :=
      ⟨by rwa [Measure.restrict_apply_univ]⟩
    refine MeasureTheory.Integrable.of_bound hgmeas.aestronglyMeasurable 1 ?_
    filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_Ioo.inter measurableSet_Iic)]
      with y hy
    have h2 : Real.exp (β * y) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hβ0 hy.1.2.le)
    have h3 : 0 < Real.exp (β * y) := Real.exp_pos _
    simp only [hg, Real.norm_eq_abs, abs_of_nonpos (by linarith : Real.exp (β * y) - 1 ≤ 0)]
    linarith
  have hIntRest : IntegrableOn g (Set.Ioo (-1 / N) 0) ν := by
    have hbound : IntegrableOn (fun y : ℝ => β * |y|) (Set.Ioo (-1 / N) 0) ν :=
      (hAbsInt.mono_set (fun y hy => ⟨by
        have h1N : (1 : ℝ) / N ≤ 1 := (div_le_one hN0).2 hN1
        have hdiv : (-1 : ℝ) / N = -(1 / N) := by rw [← neg_div]
        linarith [hy.1, h1N, hdiv], hy.2⟩)).const_mul β
    refine MeasureTheory.Integrable.mono' hbound hgmeas.aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with y hy
    have hy0 : y ≤ 0 := hy.2.le
    have h1 : β * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ0 hy0
    have h2 : Real.exp (β * y) ≤ 1 := Real.exp_le_one_iff.2 h1
    have h4 : β * y + 1 ≤ Real.exp (β * y) := Real.add_one_le_exp (β * y)
    have hnorm : ‖g y‖ = 1 - Real.exp (β * y) := by
      simp only [hg, Real.norm_eq_abs, abs_of_nonpos (by linarith : Real.exp (β * y) - 1 ≤ 0)]
      ring
    rw [hnorm, show β * |y| = -(β * y) from by rw [abs_of_nonpos hy0]; ring]
    linarith
  have hIoo_eq : Set.Ioo (-1) 0 = B n ∪ Set.Ioo (-1 / N) 0 := by
    ext y
    constructor
    · intro hy
      by_cases h : y ≤ -1 / N
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨not_le.1 h, hy.2⟩
    · intro hy
      rcases hy with ⟨hy, -⟩ | hy
      · exact hy
      · have h1N : (1 : ℝ) / N ≤ 1 := (div_le_one hN0).2 hN1
        have hdiv : (-1 : ℝ) / N = -(1 / N) := by rw [← neg_div]
        exact ⟨by linarith [hy.1, h1N, hdiv], hy.2⟩
  have hIntIoo : IntegrableOn g (Set.Ioo (-1) 0) ν := by
    rw [hIoo_eq]
    exact hIntBn.union hIntRest
  have hsplit1 : ∫ y in Set.Iio (0 : ℝ), g y ∂ν
      = ∫ y in Set.Iic (-1), g y ∂ν + ∫ y in Set.Ioo (-1) 0, g y ∂ν := by
    have h := MeasureTheory.setIntegral_union
      (Set.disjoint_left.2 (fun y hy1 hy2 => (not_lt.2 hy1) hy2.1))
      measurableSet_Ioo hIntIic hIntIoo
    have hunion : Set.Iio (0 : ℝ) = Set.Iic (-1) ∪ Set.Ioo (-1) 0 :=
      (Set.Iic_union_Ioo_eq_Iio (by norm_num : (-1 : ℝ) < 0)).symm
    rw [hunion]
    exact h
  have hsplit2 : ∫ y in Set.Ioo (-1) 0, g y ∂ν
      = ∫ y in B n, g y ∂ν + ∫ y in Set.Ioo (-1 / N) 0, g y ∂ν := by
    rw [hIoo_eq, MeasureTheory.setIntegral_union
      (Set.disjoint_left.2 (fun y hy1 hy2 => (not_lt.2 hy1.2) hy2.1))
      measurableSet_Ioo hIntBn hIntRest]
  have hIic_le : ∫ y in Set.Iic (-1), g y ∂ν ≤ 0 :=
    setIntegral_nonpos measurableSet_Iic (fun y hy => hgneg y (le_trans hy (by norm_num)))
  have hRest_le : ∫ y in Set.Ioo (-1 / N) 0, g y ∂ν ≤ 0 :=
    setIntegral_nonpos measurableSet_Ioo (fun y hy => hgneg y hy.2.le)
  have hBn_le : ∫ y in B n, g y ∂ν ≤ -(1 - Real.exp (-1)) * (ν (B n)).toReal := by
    have hpt : ∀ y ∈ B n, g y ≤ -(1 - Real.exp (-1)) := by
      intro y hy
      have hyN : y ≤ -1 / N := hy.2
      have h1 : β * y ≤ -1 := by
        have h2 : β * y ≤ β * (-1 / N) := mul_le_mul_of_nonneg_left hyN hβ0
        have h3 : β * (-1 / N) = -(β / N) := by ring
        have h4 : (1 : ℝ) ≤ β / N := by
          rw [le_div_iff₀ hN0]
          simpa [hN] using hβ
        linarith
      have h5 : Real.exp (β * y) ≤ Real.exp (-1) := Real.exp_le_exp.2 h1
      simp only [hg]
      linarith
    calc ∫ y in B n, g y ∂ν ≤ ∫ _y in B n, (-(1 - Real.exp (-1)) : ℝ) ∂ν :=
          setIntegral_mono_on hIntBn (integrableOn_const (hs := ne_of_lt hnfin))
            (measurableSet_Ioo.inter measurableSet_Iic) hpt
      _ = -(1 - Real.exp (-1)) * (ν (B n)).toReal := by
          rw [setIntegral_const, smul_eq_mul,
            show ν.real (B n) = (ν (B n)).toReal from rfl, mul_comm]
  rw [hsplit1, hsplit2]
  have hfin2 : -(1 - Real.exp (-1)) * (ν (B n)).toReal ≤ M - 1 := by
    have h1 : (1 - Real.exp (-1)) * (ν (B n)).toReal ≥ (1 - Real.exp (-1)) * K :=
      mul_le_mul_of_nonneg_left hnK hc.le
    linarith [hKc]
  linarith
