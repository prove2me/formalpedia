-- Prove2me | solution 2 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_momentsOfMixture
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T03:35:49.968705+00:00
-- url     : https://prove2.me/submissions/65e88df4-b369-4866-a593-d4c1d213d34f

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
  have hfin : rho0 (Set.Ioi 0) ≤ 1 :=
    (measure_mono Set.Ioi_subset_Ici_self).trans hmass
  haveI : IsFiniteMeasure (rho0.restrict (Set.Ioi (0 : ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt hfin ENNReal.one_lt_top⟩
  -- Gamma integral
  have inner : ∀ j : ℕ, 1 ≤ j → ∀ s : ℝ, 0 < s →
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t / s)) *
        ENNReal.ofReal ((j : ℝ) * t ^ (j - 1)) = ENNReal.ofReal ((j.factorial : ℝ) * s ^ j) := by
    intro j hj s hs
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hja : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hr : 0 < 1 / s := by positivity
    have hint : IntegrableOn (fun t : ℝ => t ^ (((k + 1 : ℕ) : ℝ) - 1) * Real.exp (-((1 / s) * t)))
        (Set.Ioi 0) := by
      have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := ((k + 1 : ℕ) : ℝ) - 1)
        (b := 1 / s) (by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) one_pos hr
      simpa [Real.rpow_one] using this
    have hval := Real.integral_rpow_mul_exp_neg_mul_Ioi hja hr
    have hcast : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
    rw [hcast] at hint hval
    have hrp : ∀ t : ℝ, t ^ (k : ℝ) = t ^ k := fun t => Real.rpow_natCast t k
    simp only [hrp] at hint hval
    have hgam : Real.Gamma ((k + 1 : ℕ) : ℝ) = (k.factorial : ℝ) := by
      rw [Nat.cast_succ]; exact Real.Gamma_nat_eq_factorial k
    rw [hgam] at hval
    have hpow : (1 / (1 / s)) ^ ((k + 1 : ℕ) : ℝ) = s ^ (k + 1) := by
      rw [one_div_one_div]; exact Real.rpow_natCast s (k + 1)
    rw [hpow] at hval
    have hint2 : Integrable (fun t : ℝ => Real.exp (-t / s) * (((k + 1 : ℕ) : ℝ) * t ^ k))
        (volume.restrict (Set.Ioi 0)) := by
      refine (hint.const_mul ((k + 1 : ℕ) : ℝ)).congr (ae_of_all _ fun t => ?_)
      show ((k + 1 : ℕ) : ℝ) * (t ^ k * Real.exp (-((1 / s) * t))) =
        Real.exp (-t / s) * (((k + 1 : ℕ) : ℝ) * t ^ k)
      have : -((1 / s) * t) = -t / s := by ring
      rw [this]; ring
    have hnn2 : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        fun t : ℝ => Real.exp (-t / s) * (((k + 1 : ℕ) : ℝ) * t ^ k) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      have ht' : (0 : ℝ) < t := ht
      positivity
    have hconv : ∀ t : ℝ, ENNReal.ofReal (Real.exp (-t / s)) *
        ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * t ^ (k + 1 - 1)) =
        ENNReal.ofReal (Real.exp (-t / s) * (((k + 1 : ℕ) : ℝ) * t ^ k)) := by
      intro t
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      simp
    simp_rw [hconv]
    rw [← ofReal_integral_eq_lintegral_ofReal hint2 hnn2]
    congr 1
    have : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / s) * (((k + 1 : ℕ) : ℝ) * t ^ k) =
        ((k + 1 : ℕ) : ℝ) * ∫ t in Set.Ioi (0 : ℝ), t ^ k * Real.exp (-((1 / s) * t)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      show Real.exp (-t / s) * (((k + 1 : ℕ) : ℝ) * t ^ k) =
        ((k + 1 : ℕ) : ℝ) * (t ^ k * Real.exp (-((1 / s) * t)))
      have : -((1 / s) * t) = -t / s := by ring
      rw [this]; ring
    rw [this, hval]
    rw [Nat.factorial_succ]; push_cast; ring
  -- Layer cake identity
  have key : ∀ j : ℕ, 1 ≤ j →
      ∫⁻ pair, ENNReal.ofReal ((Y pair) ^ j) ∂μ =
        ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal ((j.factorial : ℝ) * s ^ j) ∂rho0 := by
    intro j hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hg_int : ∀ t : ℝ, t > 0 →
        IntervalIntegrable (fun t : ℝ => ((k + 1 : ℕ) : ℝ) * t ^ (k + 1 - 1)) volume 0 t :=
      fun t _ => (by fun_prop : Continuous fun t : ℝ => ((k + 1 : ℕ) : ℝ) * t ^ (k + 1 - 1)).intervalIntegrable _ _
    have hg_nn : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        0 ≤ ((k + 1 : ℕ) : ℝ) * t ^ (k + 1 - 1) :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
        have ht' : (0 : ℝ) < t := ht
        positivity
    have h1 := lintegral_comp_eq_lintegral_meas_lt_mul μ hnn hY hg_int hg_nn
    have hFTC : ∀ y : ℝ, ∫ t in (0 : ℝ)..y, ((k + 1 : ℕ) : ℝ) * t ^ (k + 1 - 1) = y ^ (k + 1) := by
      intro y
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp only [Nat.add_sub_cancel]
      push_cast
      field_simp
      ring
    simp_rw [hFTC] at h1
    rw [h1]
    have hsurvE : ∀ t : ℝ, 0 < t → μ {a | t < Y a} =
        ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t / s)) ∂rho0 := by
      intro t ht
      have hint : Integrable (fun s : ℝ => Real.exp (-t / s)) (rho0.restrict (Set.Ioi 0)) := by
        refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
        · exact (Real.measurable_exp.comp (measurable_const.div measurable_id)).aestronglyMeasurable
        · refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_
          have hs' : (0 : ℝ) < s := hs
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (by
            have : 0 ≤ t / s := by positivity
            rw [neg_div]; linarith)
      have hnn3 : 0 ≤ᵐ[rho0.restrict (Set.Ioi (0 : ℝ))] fun s : ℝ => Real.exp (-t / s) :=
        ae_of_all _ fun s => (Real.exp_pos _).le
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn3, ← hsurv t ht,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [setLIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [hsurvE t ht])]
    have hmul : ∀ t : ℝ, (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t / s)) ∂rho0) *
        ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * t ^ (k + 1 - 1)) =
        ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t / s)) *
          ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * t ^ (k + 1 - 1)) ∂rho0 := by
      intro t
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    simp_rw [hmul]
    have hmeas : AEMeasurable (Function.uncurry fun (t s : ℝ) =>
        ENNReal.ofReal (Real.exp (-t / s)) *
          ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * t ^ (k + 1 - 1)))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (rho0.restrict (Set.Ioi (0 : ℝ)))) := by
      refine Measurable.aemeasurable ?_
      fun_prop
    rw [lintegral_lintegral_swap hmeas]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    exact inner (k + 1) (by omega) s hs
  -- conclusion
  have hrr : (rho0.restrict (Set.Ioi (0 : ℝ))).restrict (Set.Ici 0) = rho0.restrict (Set.Ioi 0) := by
    rw [Measure.restrict_restrict measurableSet_Ici,
      Set.inter_eq_right.mpr Set.Ioi_subset_Ici_self]
  refine ⟨rho0.restrict (Set.Ioi 0), ?_, ?_, ?_⟩
  · exact ((Measure.restrict_le_self (s := Set.Ioi (0 : ℝ))) (Set.Ici 0)).trans hmass
  · intro j hj hjn
    show Integrable (fun t : ℝ => t ^ j) ((rho0.restrict (Set.Ioi (0 : ℝ))).restrict (Set.Ici 0))
    rw [hrr]
    have hlt := (hInt j hj hjn).lintegral_lt_top
    rw [key j hj] at hlt
    have hI : Integrable (fun s : ℝ => (j.factorial : ℝ) * s ^ j) (rho0.restrict (Set.Ioi 0)) := by
      refine ⟨by fun_prop, ?_⟩
      have hnn4 : 0 ≤ᵐ[rho0.restrict (Set.Ioi (0 : ℝ))] fun s : ℝ => (j.factorial : ℝ) * s ^ j :=
        ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => by
          have hs' : (0 : ℝ) < s := hs
          positivity
      show ∫⁻ s, ‖(j.factorial : ℝ) * s ^ j‖ₑ ∂(rho0.restrict (Set.Ioi 0)) < ⊤
      rw [lintegral_enorm_of_ae_nonneg hnn4]
      exact hlt
    refine (hI.const_mul (1 / (j.factorial : ℝ))).congr (ae_of_all _ fun s => ?_)
    have : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    show 1 / (j.factorial : ℝ) * ((j.factorial : ℝ) * s ^ j) = s ^ j
    field_simp
  · intro j hj hjn
    rw [hrr]
    have hnn5 : 0 ≤ᵐ[μ] fun pair => (Y pair) ^ j := hnn.mono fun p hp => pow_nonneg hp j
    rw [integral_eq_lintegral_of_nonneg_ae hnn5 (hInt j hj hjn).aestronglyMeasurable, key j hj]
    have hnn6 : 0 ≤ᵐ[rho0.restrict (Set.Ioi (0 : ℝ))] fun s : ℝ => (j.factorial : ℝ) * s ^ j :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => by
        have hs' : (0 : ℝ) < s := hs
        positivity
    have hlt := (hInt j hj hjn).lintegral_lt_top
    rw [key j hj] at hlt
    have hI : AEStronglyMeasurable (fun s : ℝ => (j.factorial : ℝ) * s ^ j)
        (rho0.restrict (Set.Ioi 0)) := by fun_prop
    rw [← integral_eq_lintegral_of_nonneg_ae hnn6 hI, integral_const_mul]
