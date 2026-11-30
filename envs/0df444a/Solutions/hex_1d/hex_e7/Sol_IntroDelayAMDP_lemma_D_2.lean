-- Prove2me | solution 1 for IntroDelayAMDP.lemma_D_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:21:46.334903+00:00
-- url     : https://prove2.me/submissions/273c61d0-6360-4769-9d85-bff0073c6eff

import Mathlib

open MeasureTheory

namespace ConcLib

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Weighted pull-out for lintegrals: a nonnegative `m`-measurable weight may be moved through the
conditional expectation of a nonnegative integrable function. -/
theorem lintegral_mul_condExp (μ : Measure Ω) [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ m0) (V : Ω → ℝ) (hV : Measurable[m] V) (hV0 : ∀ ω, 0 ≤ V ω)
    (g : Ω → ℝ) (hg : Integrable g μ) (hg0 : 0 ≤ᵐ[μ] g) :
    ∫⁻ ω, ENNReal.ofReal (V ω) * ENNReal.ofReal (g ω) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (V ω) * ENNReal.ofReal ((μ[g|m]) ω) ∂μ := by
  have hcg : Integrable (μ[g|m]) μ := integrable_condExp
  have hcg0 : 0 ≤ᵐ[μ] μ[g|m] := condExp_nonneg hg0
  -- truncations
  set VN : ℕ → Ω → ℝ := fun N ω => min (V ω) N with hVN
  have hVNm : ∀ N, Measurable[m] (VN N) := fun N => hV.min measurable_const
  have hVN0 : ∀ N ω, 0 ≤ VN N ω := fun N ω => le_min (hV0 ω) (Nat.cast_nonneg N)
  have hVNb : ∀ N ω, ‖VN N ω‖ ≤ N := fun N ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hVN0 N ω)]; exact min_le_right _ _
  have key : ∀ N, ∫⁻ ω, ENNReal.ofReal (VN N ω) * ENNReal.ofReal (g ω) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (VN N ω) * ENNReal.ofReal ((μ[g|m]) ω) ∂μ := by
    intro N
    have hsm : StronglyMeasurable[m] (VN N) := (hVNm N).stronglyMeasurable
    have hi1 : Integrable (fun ω => VN N ω * g ω) μ :=
      hg.bdd_mul ((hsm.mono hm).aestronglyMeasurable) (ae_of_all _ (hVNb N))
    have hi2 : Integrable (fun ω => VN N ω * (μ[g|m]) ω) μ :=
      hcg.bdd_mul ((hsm.mono hm).aestronglyMeasurable) (ae_of_all _ (hVNb N))
    have hpull : μ[(VN N) * g|m] =ᵐ[μ] (VN N) * μ[g|m] :=
      condExp_mul_of_stronglyMeasurable_left hsm hi1 hg
    have heq : ∫ ω, VN N ω * g ω ∂μ = ∫ ω, VN N ω * (μ[g|m]) ω ∂μ := by
      have h1 : ∫ ω, (μ[(VN N) * g|m]) ω ∂μ = ∫ ω, ((VN N) * g) ω ∂μ := integral_condExp hm
      rw [integral_congr_ae hpull] at h1
      simpa [Pi.mul_apply] using h1.symm
    have e1 : (fun ω => ENNReal.ofReal (VN N ω) * ENNReal.ofReal (g ω)) =ᵐ[μ]
        fun ω => ENNReal.ofReal (VN N ω * g ω) := by
      filter_upwards with ω; rw [ENNReal.ofReal_mul (hVN0 N ω)]
    have e2 : (fun ω => ENNReal.ofReal (VN N ω) * ENNReal.ofReal ((μ[g|m]) ω)) =ᵐ[μ]
        fun ω => ENNReal.ofReal (VN N ω * (μ[g|m]) ω) := by
      filter_upwards with ω; rw [ENNReal.ofReal_mul (hVN0 N ω)]
    rw [lintegral_congr_ae e1, lintegral_congr_ae e2,
      ← ofReal_integral_eq_lintegral_ofReal hi1
        (by filter_upwards [hg0] with ω hω using mul_nonneg (hVN0 N ω) hω),
      ← ofReal_integral_eq_lintegral_ofReal hi2
        (by filter_upwards [hcg0] with ω hω using mul_nonneg (hVN0 N ω) hω), heq]
  have hsup : ∀ ω, ⨆ N : ℕ, ENNReal.ofReal (VN N ω) = ENNReal.ofReal (V ω) := by
    intro ω
    apply le_antisymm
    · exact iSup_le fun N => ENNReal.ofReal_le_ofReal (min_le_left _ _)
    · obtain ⟨N, hN⟩ := exists_nat_ge (V ω)
      exact le_iSup_of_le N (by rw [hVN]; simp only; rw [min_eq_left hN])
  have hmono : ∀ ω, Monotone fun N : ℕ => ENNReal.ofReal (VN N ω) := by
    intro ω a b hab
    exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hab))
  have hVNm0 : ∀ N, Measurable[m0] (fun ω => ENNReal.ofReal (VN N ω)) := by
    intro N
    have h1 : Measurable[m0] (VN N) := Measurable.mono (hVNm N) hm le_rfl
    exact ENNReal.measurable_ofReal.comp h1
  have L1 : ∫⁻ ω, ENNReal.ofReal (V ω) * ENNReal.ofReal (g ω) ∂μ =
      ⨆ N : ℕ, ∫⁻ ω, ENNReal.ofReal (VN N ω) * ENNReal.ofReal (g ω) ∂μ := by
    rw [← lintegral_iSup' (f := fun N ω => ENNReal.ofReal (VN N ω) * ENNReal.ofReal (g ω))]
    · congr 1; funext ω; rw [← ENNReal.iSup_mul, hsup]
    · intro N; exact (hVNm0 N).aemeasurable.mul hg.1.aemeasurable.ennreal_ofReal
    · filter_upwards with ω a b hab
      exact mul_le_mul_left (hmono ω hab) _
  have L2 : ∫⁻ ω, ENNReal.ofReal (V ω) * ENNReal.ofReal ((μ[g|m]) ω) ∂μ =
      ⨆ N : ℕ, ∫⁻ ω, ENNReal.ofReal (VN N ω) * ENNReal.ofReal ((μ[g|m]) ω) ∂μ := by
    rw [← lintegral_iSup' (f := fun N ω => ENNReal.ofReal (VN N ω) * ENNReal.ofReal ((μ[g|m]) ω))]
    · congr 1; funext ω; rw [← ENNReal.iSup_mul, hsup]
    · intro N; exact (hVNm0 N).aemeasurable.mul hcg.1.aemeasurable.ennreal_ofReal
    · filter_upwards with ω a b hab
      exact mul_le_mul_left (hmono ω hab) _
  rw [L1, L2]; simp_rw [key]

/-- Exponential supermartingale bound by induction (lintegral form). -/
theorem lintegral_exp_sum_le_one (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) (Z : ℕ → Ω → ℝ) (hZm : ∀ k, 1 ≤ k → Measurable[ℱ k] (Z k))
    (hstep : ∀ k, 1 ≤ k → ∀ V : Ω → ℝ, Measurable[ℱ (k - 1)] V → (∀ ω, 0 ≤ V ω) →
      ∫⁻ ω, ENNReal.ofReal (V ω * Real.exp (Z k ω)) ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (V ω) ∂μ)
    (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k ∈ Finset.Icc 1 n, Z k ω)) ∂μ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hS : ∀ ω, ∑ k ∈ Finset.Icc 1 (n + 1), Z k ω = Z (n + 1) ω + ∑ k ∈ Finset.Icc 1 n, Z k ω := by
      intro ω
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), add_comm]
    have hVm : Measurable[ℱ n] (fun ω => Real.exp (∑ k ∈ Finset.Icc 1 n, Z k ω)) := by
      apply Measurable.exp
      apply Finset.measurable_sum
      intro k hk
      have hk' := Finset.mem_Icc.1 hk
      exact (hZm k hk'.1).mono (ℱ.mono hk'.2) le_rfl
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k ∈ Finset.Icc 1 (n + 1), Z k ω)) ∂μ
        = ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k ∈ Finset.Icc 1 n, Z k ω) * Real.exp (Z (n + 1) ω)) ∂μ := by
          congr 1; funext ω; rw [hS, Real.exp_add, mul_comm]
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k ∈ Finset.Icc 1 n, Z k ω)) ∂μ :=
          hstep (n + 1) (by omega) _ (by simpa using hVm) (fun ω => (Real.exp_pos _).le)
      _ ≤ 1 := ih

/-- Markov step: if `∫⁻ exp(S) ≤ 1` then `μ{log(1/δ) < S} ≤ δ`. -/
theorem meas_lt_sum_le (μ : Measure Ω) (S : Ω → ℝ) (hS : Measurable S)
    (hint : ∫⁻ ω, ENNReal.ofReal (Real.exp (S ω)) ∂μ ≤ 1) (δ' : ℝ) (hδ : 0 < δ') :
    μ {ω | Real.log (1 / δ') < S ω} ≤ ENNReal.ofReal δ' := by
  have hsub : {ω | Real.log (1 / δ') < S ω} ⊆
      {ω | ENNReal.ofReal (1 / δ') ≤ ENNReal.ofReal (Real.exp (S ω))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    apply ENNReal.ofReal_le_ofReal
    have := Real.exp_lt_exp.2 hω
    rw [Real.exp_log (by positivity)] at this
    exact this.le
  have hmk := mul_meas_ge_le_lintegral₀ (μ := μ)
    (ENNReal.measurable_ofReal.comp hS.exp).aemeasurable (ENNReal.ofReal (1 / δ'))
  have h1 : ENNReal.ofReal (1 / δ') * μ {ω | Real.log (1 / δ') < S ω} ≤ 1 :=
    le_trans (mul_le_mul' le_rfl (measure_mono hsub)) (hmk.trans hint)
  have hpos : ENNReal.ofReal (1 / δ') ≠ 0 := by simp [hδ]
  have hfin : ENNReal.ofReal (1 / δ') ≠ ⊤ := ENNReal.ofReal_ne_top
  calc μ {ω | Real.log (1 / δ') < S ω}
      = (ENNReal.ofReal (1 / δ'))⁻¹ * (ENNReal.ofReal (1 / δ') * μ {ω | Real.log (1 / δ') < S ω}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hpos hfin, one_mul]
    _ ≤ (ENNReal.ofReal (1 / δ'))⁻¹ * 1 := mul_le_mul' le_rfl h1
    _ = ENNReal.ofReal δ' := by
        rw [mul_one, ← ENNReal.ofReal_inv_of_pos (by positivity)]; simp

end ConcLib



namespace ConcLib

theorem exp_le_affine (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t ≤ 1 + (Real.exp 1 - 1) * t := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by linarith : (0 : ℝ) ≤ 1 - t) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at h
  linarith

theorem exp_neg_le_quad (t : ℝ) (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  let f : ℝ → ℝ := fun u => 1 - u + u ^ 2 / 2 - Real.exp (-u)
  have hd : ∀ x, HasDerivAt f (-1 + x + Real.exp (-x)) x := by
    intro x
    have h2 := (hasDerivAt_pow 2 x).div_const 2
    have h3 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_neg x).exp
    have := (((hasDerivAt_id' x).const_sub 1).add h2).sub h3
    exact this.congr_deriv (by norm_num)
  have hmono : Monotone f := by
    apply monotone_of_deriv_nonneg
    · intro x; exact (hd x).differentiableAt
    · intro x
      rw [(hd x).deriv]
      have := Real.add_one_le_exp (-x)
      linarith
  have := hmono ht
  simp only [f] at this
  norm_num at this
  linarith

end ConcLib

namespace ConcLib

theorem lemma_D_1 {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) (X m : ℕ → Ω → ℝ) (R : ℝ) (K : ℕ) (hXa : Adapted ℱ X)
    (hX : ∀ k ω, 0 ≤ X k ω ∧ X k ω ≤ R) (hm : ∀ k, 1 ≤ k → Measurable[ℱ (k - 1)] (m k))
    (hmX : ∀ k, 1 ≤ k → μ[X k | ℱ (k - 1)] ≤ᵐ[μ] m k) (δ' : ℝ) (hδ : 0 < δ') (hδ1 : δ' < 1) :
    μ {ω | (Real.exp 1 - 1) * ∑ k ∈ Finset.Icc 1 K, m k ω + R * Real.log (1 / δ') <
      ∑ k ∈ Finset.Icc 1 K, X k ω} ≤ ENNReal.ofReal δ' := by
  -- m k ≥ 0 a.e.
  have hXm : ∀ k, Measurable[m0] (X k) := fun k => (hXa k).mono (ℱ.le k) le_rfl
  have hXint : ∀ k, Integrable (X k) μ := fun k =>
    Integrable.of_bound (hXm k).aestronglyMeasurable R (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hX k ω).1]; exact (hX k ω).2)
  have hm0 : ∀ k, 1 ≤ k → 0 ≤ᵐ[μ] m k := fun k hk => by
    filter_upwards [condExp_nonneg (m := ℱ (k - 1)) (ae_of_all μ fun ω => (hX k ω).1), hmX k hk]
      with ω h1 h2 using h1.trans h2
  obtain ⟨ω₀⟩ : Nonempty Ω := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := measure_univ (μ := μ)
    rw [Set.univ_eq_empty_iff.2 hne, measure_empty] at this
    exact zero_ne_one this
  have hR0 : 0 ≤ R := (hX 0 ω₀).1.trans (hX 0 ω₀).2
  rcases hR0.eq_or_lt with hR | hR
  · -- R = 0: X = 0, event is null
    subst hR
    have hall : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.Icc 1 K, 0 ≤ m k ω := by
      exact (Filter.eventually_all_finset _).2 fun k hk => hm0 k (Finset.mem_Icc.1 hk).1
    have : μ {ω | (Real.exp 1 - 1) * ∑ k ∈ Finset.Icc 1 K, m k ω + 0 * Real.log (1 / δ') <
        ∑ k ∈ Finset.Icc 1 K, X k ω} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hall] with ω hω
      simp only [zero_mul, add_zero, not_lt]
      have hX0 : ∑ k ∈ Finset.Icc 1 K, X k ω = 0 :=
        Finset.sum_eq_zero fun k _ => le_antisymm (hX k ω).2 (hX k ω).1
      rw [hX0]
      exact mul_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Finset.sum_nonneg hω)
    rw [this]; exact zero_le
  · set c := Real.exp 1 - 1 with hc
    have hc0 : 0 ≤ c := by rw [hc]; linarith [Real.add_one_le_exp (1 : ℝ)]
    let Z : ℕ → Ω → ℝ := fun k ω => (X k ω - c * m k ω) / R
    have hZm : ∀ k, 1 ≤ k → Measurable[ℱ k] (Z k) := by
      intro k hk
      have h1 : Measurable[ℱ k] (X k) := hXa k
      have h2 : Measurable[ℱ k] (m k) := (hm k hk).mono (ℱ.mono (Nat.sub_le k 1)) le_rfl
      exact (h1.sub (h2.const_mul c)).div_const R
    have hstep : ∀ k, 1 ≤ k → ∀ V : Ω → ℝ, Measurable[ℱ (k - 1)] V → (∀ ω, 0 ≤ V ω) →
        ∫⁻ ω, ENNReal.ofReal (V ω * Real.exp (Z k ω)) ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (V ω) ∂μ := by
      intro k hk V hV hV0
      let y : Ω → ℝ := fun ω => c * m k ω / R
      let U : Ω → ℝ := fun ω => V ω * Real.exp (-y ω)
      have hUm : Measurable[ℱ (k - 1)] U :=
        hV.mul ((((hm k hk).const_mul c).div_const R).neg.exp)
      have hU0 : ∀ ω, 0 ≤ U ω := fun ω => mul_nonneg (hV0 ω) (Real.exp_pos _).le
      let g : Ω → ℝ := fun ω => c / R * X k ω
      have hg : Integrable g μ := (hXint k).const_mul (c / R)
      have hg0 : 0 ≤ᵐ[μ] g := ae_of_all _ fun ω => mul_nonneg (div_nonneg hc0 hR.le) (hX k ω).1
      have hpt : ∀ ω, ENNReal.ofReal (V ω * Real.exp (Z k ω)) ≤
          ENNReal.ofReal (U ω) + ENNReal.ofReal (U ω) * ENNReal.ofReal (g ω) := by
        intro ω
        rw [← ENNReal.ofReal_mul (hU0 ω), ← ENNReal.ofReal_add (hU0 ω)
          (mul_nonneg (hU0 ω) (mul_nonneg (div_nonneg hc0 hR.le) (hX k ω).1))]
        apply ENNReal.ofReal_le_ofReal
        have hZ : Z k ω = -y ω + X k ω / R := by simp only [Z, y]; ring
        have hb := exp_le_affine (X k ω / R) (div_nonneg (hX k ω).1 hR.le)
          ((div_le_one hR).2 (hX k ω).2)
        calc V ω * Real.exp (Z k ω) = U ω * Real.exp (X k ω / R) := by
              simp only [U]; rw [hZ, Real.exp_add]; ring
          _ ≤ U ω * (1 + c * (X k ω / R)) := mul_le_mul_of_nonneg_left hb (hU0 ω)
          _ = U ω + U ω * g ω := by simp only [g]; ring
      have hUme : Measurable[m0] (fun ω => ENNReal.ofReal (U ω)) :=
        ENNReal.measurable_ofReal.comp (hUm.mono (ℱ.le _) le_rfl)
      have hcond : μ[g | ℱ (k - 1)] ≤ᵐ[μ] y := by
        have hs : μ[g | ℱ (k - 1)] =ᵐ[μ] (c / R) • μ[X k | ℱ (k - 1)] := by
          have : g = (c / R) • X k := by funext ω; simp [g]
          rw [this]; exact condExp_smul _ _ _
        filter_upwards [hs, hmX k hk] with ω h1 h2
        rw [h1]; simp only [Pi.smul_apply, smul_eq_mul, y]
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_left h2 (div_nonneg hc0 hR.le) |>.trans_eq (by ring)
      calc ∫⁻ ω, ENNReal.ofReal (V ω * Real.exp (Z k ω)) ∂μ
          ≤ ∫⁻ ω, (ENNReal.ofReal (U ω) + ENNReal.ofReal (U ω) * ENNReal.ofReal (g ω)) ∂μ :=
            lintegral_mono hpt
        _ = ∫⁻ ω, ENNReal.ofReal (U ω) ∂μ +
              ∫⁻ ω, ENNReal.ofReal (U ω) * ENNReal.ofReal (g ω) ∂μ := lintegral_add_left hUme _
        _ = ∫⁻ ω, ENNReal.ofReal (U ω) ∂μ +
              ∫⁻ ω, ENNReal.ofReal (U ω) * ENNReal.ofReal ((μ[g | ℱ (k - 1)]) ω) ∂μ := by
            rw [lintegral_mul_condExp μ (ℱ.le _) U hUm hU0 g hg hg0]
        _ ≤ ∫⁻ ω, ENNReal.ofReal (U ω) ∂μ +
              ∫⁻ ω, ENNReal.ofReal (U ω) * ENNReal.ofReal (y ω) ∂μ := by
            gcongr 1
            apply lintegral_mono_ae
            filter_upwards [hcond] with ω hω
            exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hω)
        _ = ∫⁻ ω, (ENNReal.ofReal (U ω) + ENNReal.ofReal (U ω) * ENNReal.ofReal (y ω)) ∂μ :=
            (lintegral_add_left hUme _).symm
        _ ≤ ∫⁻ ω, ENNReal.ofReal (V ω) ∂μ := by
            apply lintegral_mono_ae
            filter_upwards [hm0 k hk] with ω hω
            have hy0 : 0 ≤ y ω := div_nonneg (mul_nonneg hc0 hω) hR.le
            rw [← ENNReal.ofReal_mul (hU0 ω), ← ENNReal.ofReal_add (hU0 ω)
              (mul_nonneg (hU0 ω) hy0)]
            apply ENNReal.ofReal_le_ofReal
            have h1 := Real.add_one_le_exp (y ω)
            have h2 : Real.exp (-y ω) * Real.exp (y ω) = 1 := by
              rw [← Real.exp_add]; simp
            have h3 : Real.exp (-y ω) * (1 + y ω) ≤ 1 := by
              calc Real.exp (-y ω) * (1 + y ω) ≤ Real.exp (-y ω) * Real.exp (y ω) :=
                    mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
                _ = 1 := h2
            calc U ω + U ω * y ω = V ω * (Real.exp (-y ω) * (1 + y ω)) := by simp only [U]; ring
              _ ≤ V ω * 1 := mul_le_mul_of_nonneg_left h3 (hV0 ω)
              _ = V ω := mul_one _
    have hint := lintegral_exp_sum_le_one μ ℱ Z hZm hstep K
    have hSm : Measurable[m0] (fun ω => ∑ k ∈ Finset.Icc 1 K, Z k ω) := by
      apply Finset.measurable_sum
      intro k hk
      exact (hZm k (Finset.mem_Icc.1 hk).1).mono (ℱ.le k) le_rfl
    refine le_trans (measure_mono ?_) (meas_lt_sum_le μ _ hSm hint δ' hδ)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hsum : ∑ k ∈ Finset.Icc 1 K, Z k ω =
        (∑ k ∈ Finset.Icc 1 K, X k ω - c * ∑ k ∈ Finset.Icc 1 K, m k ω) / R := by
      simp only [Z]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsum, lt_div_iff₀ hR]
    linarith

theorem lemma_D_2 {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (K : ℕ) (hXa : Adapted ℱ X)
    (hX0 : ∀ k ω, 0 ≤ X k ω) (hX2 : ∀ k, MemLp (X k) 2 μ) (lam δ' : ℝ) (hlam : 0 < lam)
    (hδ : 0 < δ') (hδ1 : δ' < 1) :
    μ {ω | ∑ k ∈ Finset.Icc 1 K, X k ω < ∑ k ∈ Finset.Icc 1 K, μ[X k | ℱ (k - 1)] ω -
        lam / 2 * ∑ k ∈ Finset.Icc 1 K, μ[(fun ω' => X k ω' ^ 2) | ℱ (k - 1)] ω -
        Real.log (1 / δ') / lam} ≤ ENNReal.ofReal δ' := by
  set E : ℕ → Ω → ℝ := fun k => μ[X k | ℱ (k - 1)] with hE
  set E2 : ℕ → Ω → ℝ := fun k => μ[(fun ω' => X k ω' ^ 2) | ℱ (k - 1)] with hE2
  have hXm : ∀ k, Measurable[m0] (X k) := fun k => (hXa k).mono (ℱ.le k) le_rfl
  have hXint : ∀ k, Integrable (X k) μ := fun k => (hX2 k).integrable one_le_two
  have hX2int : ∀ k, Integrable (fun ω => X k ω ^ 2) μ := fun k => (hX2 k).integrable_sq
  have hEm : ∀ k, Measurable[ℱ (k - 1)] (E k) := fun k => stronglyMeasurable_condExp.measurable
  have hE2m : ∀ k, Measurable[ℱ (k - 1)] (E2 k) := fun k => stronglyMeasurable_condExp.measurable
  let Z : ℕ → Ω → ℝ := fun k ω => lam * (E k ω - lam / 2 * E2 k ω - X k ω)
  have hZm : ∀ k, 1 ≤ k → Measurable[ℱ k] (Z k) := by
    intro k hk
    have hle := ℱ.mono (Nat.sub_le k 1)
    exact (((hEm k).mono hle le_rfl).sub (((hE2m k).mono hle le_rfl).const_mul _)
      |>.sub (hXa k)).const_mul lam
  have hstep : ∀ k, 1 ≤ k → ∀ V : Ω → ℝ, Measurable[ℱ (k - 1)] V → (∀ ω, 0 ≤ V ω) →
      ∫⁻ ω, ENNReal.ofReal (V ω * Real.exp (Z k ω)) ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (V ω) ∂μ := by
    intro k hk V hV hV0
    let x : Ω → ℝ := fun ω => -lam * E k ω + lam ^ 2 / 2 * E2 k ω
    let U : Ω → ℝ := fun ω => V ω * Real.exp (-x ω)
    have hUm : Measurable[ℱ (k - 1)] U :=
      hV.mul ((((hEm k).const_mul (-lam)).add ((hE2m k).const_mul _)).neg.exp)
    have hU0 : ∀ ω, 0 ≤ U ω := fun ω => mul_nonneg (hV0 ω) (Real.exp_pos _).le
    let g : Ω → ℝ := fun ω => Real.exp (-lam * X k ω)
    have hgm : Measurable[m0] g := ((hXm k).const_mul (-lam)).exp
    have hg : Integrable g μ :=
      Integrable.of_bound hgm.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        have := hX0 k ω; nlinarith)
    have hg0 : 0 ≤ᵐ[μ] g := ae_of_all _ fun ω => (Real.exp_pos _).le
    let h : Ω → ℝ := (fun _ => (1 : ℝ)) + (-lam) • X k + (lam ^ 2 / 2) • (fun ω => X k ω ^ 2)
    have hint_h : Integrable h μ :=
      ((integrable_const (1 : ℝ)).add ((hXint k).smul _)).add ((hX2int k).smul _)
    have hgh : g ≤ᵐ[μ] h := ae_of_all _ fun ω => by
      have := exp_neg_le_quad (lam * X k ω) (mul_nonneg hlam.le (hX0 k ω))
      simp only [g, h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [neg_mul]; nlinarith [this]
    have hch : μ[h | ℱ (k - 1)] =ᵐ[μ] fun ω => 1 - lam * E k ω + lam ^ 2 / 2 * E2 k ω := by
      have h1 := condExp_add ((integrable_const (1 : ℝ)).add ((hXint k).smul (-lam)))
        ((hX2int k).smul (lam ^ 2 / 2)) (ℱ (k - 1))
      have h2 := condExp_add (integrable_const (1 : ℝ)) ((hXint k).smul (-lam)) (ℱ (k - 1)) (μ := μ)
      have h3 := condExp_smul (μ := μ) (-lam) (X k) (ℱ (k - 1))
      have h4 := condExp_smul (μ := μ) (lam ^ 2 / 2) (fun ω => X k ω ^ 2) (ℱ (k - 1))
      have h5 : μ[(fun _ => (1 : ℝ)) | ℱ (k - 1)] = fun _ => 1 := condExp_const (ℱ.le _) 1
      filter_upwards [h1, h2, h3, h4] with ω e1 e2 e3 e4
      simp only [h]
      rw [e1, Pi.add_apply, e2, Pi.add_apply, e3, e4, h5]
      simp only [Pi.smul_apply, smul_eq_mul, E, E2]
      ring
    have hcond : μ[g | ℱ (k - 1)] ≤ᵐ[μ] fun ω => 1 - lam * E k ω + lam ^ 2 / 2 * E2 k ω := by
      filter_upwards [condExp_mono (m := ℱ (k - 1)) hg hint_h hgh, hch] with ω h1 h2
      exact h1.trans_eq h2
    have hpt : ∀ ω, ENNReal.ofReal (V ω * Real.exp (Z k ω)) =
        ENNReal.ofReal (U ω) * ENNReal.ofReal (g ω) := by
      intro ω
      rw [← ENNReal.ofReal_mul (hU0 ω)]
      congr 1
      simp only [U, g, Z, x]
      rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
    calc ∫⁻ ω, ENNReal.ofReal (V ω * Real.exp (Z k ω)) ∂μ
        = ∫⁻ ω, ENNReal.ofReal (U ω) * ENNReal.ofReal (g ω) ∂μ := by simp_rw [hpt]
      _ = ∫⁻ ω, ENNReal.ofReal (U ω) * ENNReal.ofReal ((μ[g | ℱ (k - 1)]) ω) ∂μ :=
          lintegral_mul_condExp μ (ℱ.le _) U hUm hU0 g hg hg0
      _ ≤ ∫⁻ ω, ENNReal.ofReal (V ω) ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [hcond] with ω hω
          rw [← ENNReal.ofReal_mul (hU0 ω)]
          apply ENNReal.ofReal_le_ofReal
          have hb : 1 - lam * E k ω + lam ^ 2 / 2 * E2 k ω ≤ Real.exp (x ω) := by
            have := Real.add_one_le_exp (x ω); simp only [x] at this ⊢; linarith
          calc U ω * (μ[g | ℱ (k - 1)]) ω ≤ U ω * Real.exp (x ω) :=
                mul_le_mul_of_nonneg_left (hω.trans hb) (hU0 ω)
            _ = V ω := by
                simp only [U]; rw [mul_assoc, ← Real.exp_add]; simp
  have hint := ConcLib.lintegral_exp_sum_le_one μ ℱ Z hZm hstep K
  have hSm : Measurable[m0] (fun ω => ∑ k ∈ Finset.Icc 1 K, Z k ω) := by
    apply Finset.measurable_sum
    intro k hk
    exact (hZm k (Finset.mem_Icc.1 hk).1).mono (ℱ.le k) le_rfl
  refine le_trans (measure_mono ?_) (ConcLib.meas_lt_sum_le μ _ hSm hint δ' hδ)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hsum : ∑ k ∈ Finset.Icc 1 K, Z k ω = lam * (∑ k ∈ Finset.Icc 1 K, E k ω -
      lam / 2 * ∑ k ∈ Finset.Icc 1 K, E2 k ω - ∑ k ∈ Finset.Icc 1 K, X k ω) := by
    simp only [Z]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsum]
  have := (div_lt_iff₀' hlam).1 (by linarith : Real.log (1 / δ') / lam <
    ∑ k ∈ Finset.Icc 1 K, E k ω - lam / 2 * ∑ k ∈ Finset.Icc 1 K, E2 k ω -
      ∑ k ∈ Finset.Icc 1 K, X k ω)
  linarith

end ConcLib

open MeasureTheory

theorem solution {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (K : ℕ) (hXa : Adapted ℱ X)
    (hX0 : ∀ k ω, 0 ≤ X k ω) (hX2 : ∀ k, MemLp (X k) 2 μ) (lam δ' : ℝ) (hlam : 0 < lam)
    (hδ : 0 < δ') (hδ1 : δ' < 1) :
    μ {ω | ∑ k ∈ Finset.Icc 1 K, X k ω < ∑ k ∈ Finset.Icc 1 K, μ[X k | ℱ (k - 1)] ω -
        lam / 2 * ∑ k ∈ Finset.Icc 1 K, μ[(fun ω' => X k ω' ^ 2) | ℱ (k - 1)] ω -
        Real.log (1 / δ') / lam} ≤ ENNReal.ofReal δ' :=
  ConcLib.lemma_D_2 μ ℱ X K hXa hX0 hX2 lam δ' hlam hδ hδ1
