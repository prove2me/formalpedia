-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_momentsOfMixture
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T03:28:18.408115+00:00
-- url     : https://prove2.me/submissions/35da7d31-372e-4fda-9ec8-d8b3d4acd588

import Mathlib
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
    ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure (Ω × E)) [IsProbabilityMeasure μ]
    (Y : Ω × E → ℝ) (rho0 : Measure ℝ) (n : ℕ)
    (hY : AEMeasurable Y μ)
    (hnn : ∀ᵐ pair ∂μ, 0 ≤ Y pair)
    (hmass : rho0 (Set.Ici 0) ≤ 1)
    (hsurv : ∀ y : ℝ, 0 < y → (μ {pair : Ω × E | y < Y pair}).toReal =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-y / t) ∂rho0)
    (hInt : ∀ j : ℕ, 1 ≤ j → j ≤ n → Integrable (fun pair => (Y pair) ^ j) μ),
    ∃ ρ : Measure ℝ, ρ (Set.Ici 0) ≤ 1 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ n → IntegrableOn (fun t : ℝ => t ^ j) (Set.Ici 0) ρ) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ n → (∫ pair, (Y pair) ^ j ∂μ) =
        (Nat.factorial j : ℝ) * ∫ t in Set.Ici (0 : ℝ), t ^ j ∂ρ) := by
  intro Ω E _ _ μ _ Y rho0 n hY hnn hmass hsurv hInt
  -- Core computation for j = k + 1.
  have core : ∀ k : ℕ, k + 1 ≤ n →
      IntegrableOn (fun t : ℝ => t ^ (k + 1)) (Set.Ici 0) rho0 ∧
      (∫ pair, (Y pair) ^ (k + 1) ∂μ) =
        (Nat.factorial (k + 1) : ℝ) * ∫ t in Set.Ici (0 : ℝ), t ^ (k + 1) ∂rho0 := by
    intro k hk
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    haveI : IsFiniteMeasure (rho0.restrict (Set.Ioi (0 : ℝ))) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (le_trans (measure_mono Set.Ioi_subset_Ici_self) hmass)
        ENNReal.one_lt_top⟩
    -- Step A: layer cake with g y = (k+1) * y^k.
    have hIntval : ∀ z : ℝ, ∫ t in (0 : ℝ)..z, ((k : ℝ) + 1) * t ^ k = z ^ (k + 1) := by
      intro z
      rw [intervalIntegral.integral_const_mul, integral_pow,
        zero_pow (Nat.succ_ne_zero k), sub_zero]
      field_simp
    have hA : ∫⁻ pair, ENNReal.ofReal ((Y pair) ^ (k + 1)) ∂μ
        = ∫⁻ y in Set.Ioi 0, μ {pair | y < Y pair} *
            ENNReal.ofReal (((k : ℝ) + 1) * y ^ k) := by
      have h := lintegral_comp_eq_lintegral_meas_lt_mul μ hnn hY
        (g := fun y => ((k : ℝ) + 1) * y ^ k)
        (fun t _ => ((continuous_const.mul (continuous_pow k)).intervalIntegrable 0 t))
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
          exact mul_nonneg (by positivity) (pow_nonneg hy.le k))
      rw [← h]
      refine lintegral_congr (fun pair => ?_)
      congr 1
      exact (hIntval (Y pair)).symm
    -- Step B: substitute the survival identity pointwise for y > 0.
    have hB : ∀ y : ℝ, 0 < y →
        μ {pair | y < Y pair} * ENNReal.ofReal (((k : ℝ) + 1) * y ^ k)
        = ∫⁻ t in Set.Ioi 0,
            ENNReal.ofReal (Real.exp (-y / t) * (((k : ℝ) + 1) * y ^ k)) ∂rho0 := by
      intro y hy
      have hcont : ContinuousOn (fun t => Real.exp (-y / t)) (Set.Ioi (0 : ℝ)) := by
        apply Real.continuous_exp.continuousOn.comp _ (Set.mapsTo_univ _ _)
        exact continuousOn_const.div continuousOn_id (fun t ht => ne_of_gt ht)
      have hIntExp : Integrable (fun t => Real.exp (-y / t))
          (rho0.restrict (Set.Ioi (0 : ℝ))) := by
        apply Integrable.of_bound
          ((hcont.aemeasurable measurableSet_Ioi).aestronglyMeasurable) 1
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy.le) ht.le)
      have hfm : AEMeasurable (fun t => ENNReal.ofReal (Real.exp (-y / t)))
          (rho0.restrict (Set.Ioi (0 : ℝ))) :=
        (ENNReal.continuous_ofReal.comp_continuousOn hcont).aemeasurable
          measurableSet_Ioi
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), hsurv y hy,
        ofReal_integral_eq_lintegral_ofReal hIntExp
          (Eventually.of_forall fun t => Real.exp_nonneg _),
        ← lintegral_mul_const'' _ hfm]
      refine lintegral_congr (fun t => ?_)
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
    -- Step C: Tonelli swap.
    have hC : ∫⁻ y in Set.Ioi 0, ∫⁻ t in Set.Ioi 0,
          ENNReal.ofReal (Real.exp (-y / t) * (((k : ℝ) + 1) * y ^ k)) ∂rho0
        = ∫⁻ t in Set.Ioi 0, ∫⁻ y in Set.Ioi 0,
          ENNReal.ofReal (Real.exp (-y / t) * (((k : ℝ) + 1) * y ^ k)) ∂volume
          ∂rho0 := by
      have hmeas : AEMeasurable
          (Function.uncurry fun y t =>
            ENNReal.ofReal (Real.exp (-y / t) * (((k : ℝ) + 1) * y ^ k)))
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod (rho0.restrict (Set.Ioi (0 : ℝ)))) := by
        apply Measurable.aemeasurable
        exact ENNReal.measurable_ofReal.comp
          ((Real.measurable_exp.comp (measurable_fst.neg.div measurable_snd)).mul
            (measurable_const.mul (measurable_fst.pow_const k)))
      exact lintegral_lintegral_swap hmeas
    -- Step D: the inner Gamma integral, for t > 0.
    have hyk : ∀ y : ℝ, y ^ ((k : ℝ) + 1 - 1) = y ^ k := fun y => by
      rw [add_sub_cancel_right, Real.rpow_natCast]
    have hD : ∀ t : ℝ, 0 < t →
        ∫⁻ y in Set.Ioi 0,
          ENNReal.ofReal (Real.exp (-y / t) * (((k : ℝ) + 1) * y ^ k)) ∂volume
        = ENNReal.ofReal ((Nat.factorial (k + 1) : ℝ) * t ^ (k + 1)) := by
      intro t ht
      have hrpowt : t ^ ((k : ℝ) + 1) = t ^ (k + 1) := by
        rw [show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by norm_cast, Real.rpow_natCast]
      have hgamma := Real.integral_rpow_mul_exp_neg_mul_Ioi
        (show (0 : ℝ) < (k : ℝ) + 1 by positivity) (one_div_pos.mpr ht)
      rw [one_div_one_div, hrpowt, Real.Gamma_nat_eq_factorial] at hgamma
      -- hgamma : ∫ y in Ioi 0, y ^ ((k:ℝ)+1-1) * exp (-(1/t * y)) = t^(k+1) * (k ! : ℝ)
      have hcong : (∫ y in Set.Ioi (0 : ℝ),
            Real.exp (-y / t) * (((k : ℝ) + 1) * y ^ k))
          = ((k : ℝ) + 1) * ∫ y in Set.Ioi (0 : ℝ),
              y ^ ((k : ℝ) + 1 - 1) * Real.exp (-(1 / t * y)) := by
        have step1 : (∫ y in Set.Ioi (0 : ℝ),
              Real.exp (-y / t) * (((k : ℝ) + 1) * y ^ k))
            = ∫ y in Set.Ioi (0 : ℝ), ((k : ℝ) + 1) * (y ^ k * Real.exp (-y / t)) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro y _
          ring
        rw [step1, integral_const_mul]
        congr 1
        apply setIntegral_congr_fun measurableSet_Ioi
        intro y _
        show y ^ k * Real.exp (-y / t)
          = y ^ ((k : ℝ) + 1 - 1) * Real.exp (-(1 / t * y))
        rw [hyk y, show (-y) / t = -((1 : ℝ) / t * y) by
          rw [mul_comm ((1 : ℝ) / t) y, mul_one_div, neg_div]]
      have hval : (∫ y in Set.Ioi (0 : ℝ),
            Real.exp (-y / t) * (((k : ℝ) + 1) * y ^ k))
          = (Nat.factorial (k + 1) : ℝ) * t ^ (k + 1) := by
        rw [hcong, hgamma, Nat.factorial_succ]
        push_cast
        ring
      have hIntY : IntegrableOn
          (fun y => Real.exp (-y / t) * (((k : ℝ) + 1) * y ^ k)) (Set.Ioi 0) volume :=
        Integrable.of_integral_ne_zero (μ := volume.restrict (Set.Ioi (0 : ℝ))) (by
          rw [hval]
          exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')
            (pow_ne_zero _ ht.ne'))
      rw [← ofReal_integral_eq_lintegral_ofReal hIntY (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        exact mul_nonneg (Real.exp_nonneg _)
          (mul_nonneg (by positivity) (pow_nonneg hy.le k))), hval]
    -- Step E: assemble the lintegral identity.
    have hE : ∫⁻ pair, ENNReal.ofReal ((Y pair) ^ (k + 1)) ∂μ
        = ENNReal.ofReal (Nat.factorial (k + 1) : ℝ) *
          ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (t ^ (k + 1)) ∂rho0 := by
      rw [hA]
      calc ∫⁻ y in Set.Ioi 0, μ {pair | y < Y pair} *
              ENNReal.ofReal (((k : ℝ) + 1) * y ^ k) ∂volume
          = ∫⁻ y in Set.Ioi 0, ∫⁻ t in Set.Ioi 0,
              ENNReal.ofReal (Real.exp (-y / t) * (((k : ℝ) + 1) * y ^ k)) ∂rho0
              ∂volume := by
            apply lintegral_congr_ae
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
            exact hB y hy
        _ = ∫⁻ t in Set.Ioi 0, ∫⁻ y in Set.Ioi 0,
              ENNReal.ofReal (Real.exp (-y / t) * (((k : ℝ) + 1) * y ^ k)) ∂volume
              ∂rho0 := hC
        _ = ∫⁻ t in Set.Ioi 0,
              ENNReal.ofReal ((Nat.factorial (k + 1) : ℝ) * t ^ (k + 1)) ∂rho0 := by
            apply lintegral_congr_ae
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact hD t ht
        _ = ENNReal.ofReal (Nat.factorial (k + 1) : ℝ) *
              ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (t ^ (k + 1)) ∂rho0 := by
            have hfm2 : Measurable (fun t => ENNReal.ofReal (t ^ (k + 1))) :=
              ENNReal.measurable_ofReal.comp (continuous_pow _).measurable
            rw [← lintegral_const_mul _ hfm2]
            refine lintegral_congr (fun t => ?_)
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    -- Step F: finiteness, integrability on Ici 0, and the Bochner identity.
    have hfinY : ∫⁻ pair, ENNReal.ofReal ((Y pair) ^ (k + 1)) ∂μ < ⊤ :=
      (hInt (k + 1) (by omega) hk).lintegral_lt_top
    have hLfin : ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (t ^ (k + 1)) ∂rho0 < ⊤ := by
      have h0 : ENNReal.ofReal (Nat.factorial (k + 1) : ℝ) ≠ 0 := by
        rw [Ne, ENNReal.ofReal_eq_zero]
        exact not_le.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
      have hLne : ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (t ^ (k + 1)) ∂rho0 ≠ ⊤ := by
        intro htop
        have htop2 : ENNReal.ofReal (Nat.factorial (k + 1) : ℝ) *
            ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (t ^ (k + 1)) ∂rho0 = ⊤ :=
          ENNReal.mul_eq_top.mpr (Or.inl ⟨h0, htop⟩)
        rw [← hE] at htop2
        exact (ne_top_of_lt hfinY) htop2
      exact lt_top_iff_ne_top.mpr hLne
    have hIntOnIoi : IntegrableOn (fun t : ℝ => t ^ (k + 1)) (Set.Ioi 0) rho0 := by
      refine ⟨(continuous_pow _).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact pow_nonneg ht.le _)]
      exact hLfin
    have hIntOnIci : IntegrableOn (fun t : ℝ => t ^ (k + 1)) (Set.Ici 0) rho0 :=
      (integrableOn_Ici_iff_integrableOn_Ioi'
        (f := fun t : ℝ => t ^ (k + 1)) (b := (0 : ℝ))
        (hb := show rho0 {0} ≠ ⊤ from
          ne_top_of_le_ne_top ENNReal.one_ne_top
            (le_trans (measure_mono
              (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr (le_refl 0)))) hmass))
        (hb' := show ‖(0 : ℝ) ^ (k + 1)‖ₑ ≠ ⊤ by
          simp [zero_pow (Nat.succ_ne_zero k)])).mpr hIntOnIoi
    have hId : (∫ pair, (Y pair) ^ (k + 1) ∂μ)
        = (Nat.factorial (k + 1) : ℝ) * ∫ t in Set.Ici (0 : ℝ), t ^ (k + 1) ∂rho0 := by
      have h1 : (∫ pair, (Y pair) ^ (k + 1) ∂μ)
          = (∫⁻ pair, ENNReal.ofReal ((Y pair) ^ (k + 1)) ∂μ).toReal :=
        integral_eq_lintegral_of_nonneg_ae
          (by
            filter_upwards [hnn] with pair hp
            exact pow_nonneg hp _)
          (hInt (k + 1) (by omega) hk).aestronglyMeasurable
      have h2 : ∫ t in Set.Ici (0 : ℝ), t ^ (k + 1) ∂rho0
          = (∫⁻ t in Set.Ioi 0, ENNReal.ofReal (t ^ (k + 1)) ∂rho0).toReal := by
        rw [integral_eq_lintegral_of_nonneg_ae
          (μ := rho0.restrict (Set.Ici 0))
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
            exact pow_nonneg ht _)
          hIntOnIci.aestronglyMeasurable]
        congr 1
        have hset : Set.Ici (0 : ℝ) = Set.Ioi 0 ∪ {0} := by
          ext t
          simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff]
          constructor
          · intro h
            rcases le_iff_lt_or_eq.mp h with h | h
            · exact Or.inl h
            · exact Or.inr h.symm
          · intro h
            rcases h with h | h
            · exact le_of_lt h
            · rw [h]
        rw [hset, lintegral_union (measurableSet_singleton (0 : ℝ)) (by
          simp [Set.disjoint_singleton_right]), lintegral_singleton]
        simp [zero_pow (Nat.succ_ne_zero k)]
      rw [h1, hE, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _), ← h2]
    exact ⟨hIntOnIci, hId⟩
  refine ⟨rho0, hmass, ?_, ?_⟩
  · intro j hj1 hjn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact (core k hjn).1
  · intro j hj1 hjn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact (core k hjn).2
