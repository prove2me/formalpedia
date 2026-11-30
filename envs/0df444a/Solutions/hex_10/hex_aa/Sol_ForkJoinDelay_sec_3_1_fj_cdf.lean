-- Prove2me | solution 1 for ForkJoinDelay.sec_3_1_fj_cdf
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T06:32:17.659135+00:00
-- url     : https://prove2.me/submissions/4b9f9020-b7a0-4584-b1c6-a294046c5201

import Mathlib

open MeasureTheory ProbabilityTheory

private lemma gammaPDF_conv_exp (m : ℕ) (r : ℝ) (hr : 0 < r) (z : ℝ) :
    ∫⁻ u : ℝ, gammaPDF ((m + 1 : ℕ) : ℝ) r u * gammaPDF 1 r (z - u) =
      gammaPDF ((m + 2 : ℕ) : ℝ) r z := by
  by_cases hz : z < 0
  · rw [gammaPDF_of_neg hz]
    have hzero : ∀ u : ℝ, gammaPDF ((m + 1 : ℕ) : ℝ) r u * gammaPDF 1 r (z - u) = 0 := fun u => by
      by_cases hu : u < 0
      · rw [gammaPDF_of_neg hu, zero_mul]
      · have hzu : z - u < 0 := by linarith
        rw [gammaPDF_of_neg hzu, mul_zero]
    simp_rw [hzero]
    simp
  · push Not at hz
    let φ : ℝ → ℝ := fun u => gammaPDFReal ((m + 1 : ℕ) : ℝ) r u * gammaPDFReal 1 r (z - u)
    have h_eq_ind : (fun u : ℝ => gammaPDF ((m + 1 : ℕ) : ℝ) r u * gammaPDF 1 r (z - u)) =
        (Set.Icc 0 z).indicator (fun u => ENNReal.ofReal (φ u)) := by
      ext u
      by_cases hu : u ∈ Set.Icc 0 z
      · rcases hu with ⟨hu0, huz⟩
        have hzu : 0 ≤ z - u := sub_nonneg.mpr huz
        rw [Set.indicator_of_mem (show u ∈ Set.Icc 0 z from ⟨hu0, huz⟩)]
        simp only [gammaPDF, φ]
        rw [← ENNReal.ofReal_mul (gammaPDFReal_nonneg (by positivity) hr u)]
      · rw [Set.indicator_of_notMem hu]
        simp only [Set.mem_Icc, not_and_or, not_le] at hu
        rcases hu with hu0 | huz
        · rw [gammaPDF_of_neg hu0, zero_mul]
        · have hzu : z - u < 0 := by linarith
          rw [gammaPDF_of_neg hzu, mul_zero]
    rw [h_eq_ind, lintegral_indicator measurableSet_Icc]
    have hφ_cont : ContinuousOn (fun u => r ^ ((m + 1 : ℕ) : ℝ) / Real.Gamma ((m + 1 : ℕ) : ℝ) *
        u ^ m * Real.exp (-(r * u)) * (r ^ (1 : ℝ) / Real.Gamma 1 * (z - u) ^ ((1 : ℝ) - 1) *
        Real.exp (-(r * (z - u))))) (Set.Icc 0 z) := by
      have hc : Continuous (fun u : ℝ => r ^ ((m + 1 : ℕ) : ℝ) / Real.Gamma ((m + 1 : ℕ) : ℝ) *
          u ^ m * Real.exp (-(r * u)) * (r * Real.exp (-(r * (z - u))))) := by fun_prop
      refine hc.continuousOn.congr fun u _ => ?_
      simp [Real.Gamma_one, Real.rpow_one]
    have hφ_eq : Set.EqOn φ (fun u => r ^ (m + 2) / (m.factorial : ℝ) *
        Real.exp (-(r * z)) * u ^ m) (Set.Icc 0 z) := by
      intro u hu
      rcases hu with ⟨hu0, huz⟩
      have hzu : 0 ≤ z - u := sub_nonneg.mpr huz
      dsimp [φ, gammaPDFReal]
      rw [if_pos hu0, if_pos hzu, Real.Gamma_one, sub_self, Real.rpow_zero, Real.rpow_one]
      have hGam : Real.Gamma ((m + 1 : ℕ) : ℝ) = (m.factorial : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using Real.Gamma_nat_eq_factorial m
      have hrpow_u : u ^ (((m + 1 : ℕ) : ℝ) - 1) = u ^ m := by
        rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring, Real.rpow_natCast]
      rw [hGam, hrpow_u, Real.rpow_natCast]
      calc (r ^ (m + 1) / (m.factorial : ℝ) * u ^ m * Real.exp (-(r * u))) *
            (r / 1 * 1 * Real.exp (-(r * (z - u))))
          = r ^ (m + 1) * r / (m.factorial : ℝ) * (Real.exp (-(r * u)) * Real.exp (-(r * (z - u)))) *
              u ^ m := by ring
        _ = r ^ (m + 2) / (m.factorial : ℝ) * Real.exp (-(r * z)) * u ^ m := by
            rw [← pow_succ, ← Real.exp_add]
            congr 2
            ring_nf
    let ψ : ℝ → ℝ := fun u => r ^ (m + 2) / (m.factorial : ℝ) * Real.exp (-(r * z)) * u ^ m
    have h_int_ψ : IntegrableOn ψ (Set.Icc 0 z) volume := by
      have hc : Continuous ψ := by fun_prop
      exact hc.continuousOn.integrableOn_compact isCompact_Icc
    have h_int_φ : IntegrableOn φ (Set.Icc 0 z) volume :=
      h_int_ψ.congr_fun (fun u hu => (hφ_eq hu).symm) measurableSet_Icc
    have hφ_nn : ∀ u : ℝ, 0 ≤ φ u := fun u =>
      mul_nonneg (gammaPDFReal_nonneg (by positivity) hr u) (gammaPDFReal_nonneg zero_lt_one hr (z - u))
    rw [← ofReal_integral_eq_lintegral_ofReal h_int_φ (Filter.Eventually.of_forall hφ_nn)]
    rw [setIntegral_congr_fun measurableSet_Icc hφ_eq, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hz]
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
    rw [gammaPDF_of_nonneg hz]
    congr 1
    have hGam2 : Real.Gamma ((m + 2 : ℕ) : ℝ) = ((m + 1).factorial : ℝ) := by
      rw [show ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
      exact Real.Gamma_nat_eq_factorial (m + 1)
    have hfac : ((m + 1).factorial : ℝ) = (m.factorial : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]
    have hrpow_z : z ^ (((m + 2 : ℕ) : ℝ) - 1) = z ^ (m + 1) := by
      rw [show ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [hGam2, hfac, hrpow_z, Real.rpow_natCast]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmfac : (m.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hm1, hmfac]
    push_cast
    ring

private lemma gammaMeasure_add_exp (m : ℕ) (r : ℝ) (hr : 0 < r) :
    ((gammaMeasure ((m + 1 : ℕ) : ℝ) r).prod (expMeasure r)).map (fun p : ℝ × ℝ => p.1 + p.2) =
      gammaMeasure ((m + 2 : ℕ) : ℝ) r := by
  have : IsProbabilityMeasure (gammaMeasure ((m + 1 : ℕ) : ℝ) r) :=
    isProbabilityMeasure_gammaMeasure (by positivity) hr
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hadd_meas : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
  ext s hs
  rw [Measure.map_apply hadd_meas hs, ← lintegral_indicator_one (hs.preimage hadd_meas)]
  have hpre : (fun p : ℝ × ℝ => ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' s).indicator (1 : ℝ × ℝ → ENNReal) p) =
      fun p : ℝ × ℝ => s.indicator (fun _ => (1 : ENNReal)) (p.1 + p.2) := by
    ext p
    by_cases h : p.1 + p.2 ∈ s <;> simp [Set.mem_preimage, h]
  rw [hpre, lintegral_prod _ (by fun_prop)]
  simp only [expMeasure]
  have hf1 : Measurable (gammaPDF 1 r) := (measurable_gammaPDFReal 1 r).ennreal_ofReal
  have hf_m1 : Measurable (gammaPDF ((m + 1 : ℕ) : ℝ) r) :=
    (measurable_gammaPDFReal ((m + 1 : ℕ) : ℝ) r).ennreal_ofReal
  have hinner : ∀ u : ℝ,
      ∫⁻ v : ℝ, s.indicator (fun _ => (1 : ENNReal)) (u + v) ∂gammaMeasure 1 r =
        ∫⁻ z : ℝ, gammaPDF 1 r (z - u) * s.indicator (fun _ => (1 : ENNReal)) z := by
    intro u
    have hg1 : Measurable (fun v : ℝ => s.indicator (fun _ => (1 : ENNReal)) (u + v)) :=
      (measurable_const.indicator hs).comp (measurable_const.add measurable_id)
    rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul volume hf1 hg1]
    dsimp only [Pi.mul_apply]
    have hshift : (fun v : ℝ => gammaPDF 1 r v * s.indicator (fun _ => (1 : ENNReal)) (u + v)) =
        fun v => (fun z : ℝ => gammaPDF 1 r (z - u) * s.indicator (fun _ => (1 : ENNReal)) z) (v + u) := by
      ext v
      simp [add_comm]
    rw [hshift]
    exact lintegral_add_right_eq_self (μ := volume)
      (fun z : ℝ => gammaPDF 1 r (z - u) * s.indicator (fun _ => (1 : ENNReal)) z) u
  simp_rw [hinner, gammaMeasure]
  have hg_outer : Measurable (fun u : ℝ =>
      ∫⁻ z : ℝ, gammaPDF 1 r (z - u) * s.indicator (fun _ => (1 : ENNReal)) z) :=
    Measurable.lintegral_prod_right'
      (f := fun p : ℝ × ℝ => gammaPDF 1 r (p.2 - p.1) * s.indicator (fun _ => (1 : ENNReal)) p.2)
      (((measurable_gammaPDFReal 1 r).comp (measurable_snd.sub measurable_fst)).ennreal_ofReal.mul
        ((measurable_const.indicator hs).comp measurable_snd))
  rw [lintegral_withDensity_eq_lintegral_mul volume hf_m1 hg_outer]
  dsimp only [Pi.mul_apply]
  have hswap : ∫⁻ u : ℝ, gammaPDF ((m + 1 : ℕ) : ℝ) r u *
      ∫⁻ z : ℝ, gammaPDF 1 r (z - u) * s.indicator (fun _ => (1 : ENNReal)) z =
      ∫⁻ z : ℝ, (∫⁻ u : ℝ, gammaPDF ((m + 1 : ℕ) : ℝ) r u * gammaPDF 1 r (z - u)) *
        s.indicator (fun _ => (1 : ENNReal)) z := by
    have hg_z : ∀ u : ℝ, Measurable (fun z : ℝ => gammaPDF 1 r (z - u) * s.indicator (fun _ => (1 : ENNReal)) z) :=
      fun u => ((measurable_gammaPDFReal 1 r).comp (measurable_id.sub measurable_const)).ennreal_ofReal.mul
        (measurable_const.indicator hs)
    have h1 : (fun u : ℝ => gammaPDF ((m + 1 : ℕ) : ℝ) r u *
        ∫⁻ z : ℝ, gammaPDF 1 r (z - u) * s.indicator (fun _ => (1 : ENNReal)) z) =
        fun u : ℝ => ∫⁻ z : ℝ, gammaPDF ((m + 1 : ℕ) : ℝ) r u *
          (gammaPDF 1 r (z - u) * s.indicator (fun _ => (1 : ENNReal)) z) := by
      ext u
      exact (lintegral_const_mul _ (hg_z u)).symm
    rw [h1, lintegral_lintegral_swap]
    · refine lintegral_congr fun z => ?_
      have hg_u : Measurable (fun u : ℝ => gammaPDF ((m + 1 : ℕ) : ℝ) r u * gammaPDF 1 r (z - u)) :=
        (measurable_gammaPDFReal ((m + 1 : ℕ) : ℝ) r).ennreal_ofReal.mul
          ((measurable_gammaPDFReal 1 r).comp (measurable_const.sub measurable_id)).ennreal_ofReal
      rw [← lintegral_mul_const _ hg_u]
      refine lintegral_congr fun u => ?_
      ring
    · refine (((measurable_gammaPDFReal ((m + 1 : ℕ) : ℝ) r).comp measurable_fst).ennreal_ofReal.mul
        (((measurable_gammaPDFReal 1 r).comp (measurable_snd.sub measurable_fst)).ennreal_ofReal.mul
          ((measurable_const.indicator hs).comp measurable_snd))).aemeasurable
  rw [hswap]
  simp_rw [gammaPDF_conv_exp m r hr]
  rw [withDensity_apply _ hs, ← lintegral_indicator hs]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ s <;> simp [hz]

private lemma gammaMeasure_Iic_toReal (k : ℕ) (hk : 1 ≤ k) (r : ℝ) (hr : 0 < r) (t : ℝ) (ht : 0 ≤ t) :
    (gammaMeasure (k : ℝ) r (Set.Iic t)).toReal =
      1 - ∑ m ∈ Finset.range k, Real.exp (-(r * t)) * (r * t) ^ m / (m.factorial : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [gammaMeasure, withDensity_apply _ measurableSet_Iic]
  have hpart : Set.Iic t = Set.Iio 0 ∪ Set.Icc 0 t := by
    ext x
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_Icc]
    constructor
    · intro hx
      rcases lt_or_ge x 0 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hx⟩
    · rintro (h | ⟨_, hx⟩)
      · linarith
      · exact hx
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Icc 0 t) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 => not_le.mpr hx1 hx2.1
  rw [hpart, lintegral_union measurableSet_Icc hdisj, lintegral_gammaPDF_of_nonpos le_rfl, zero_add]
  let φ : ℝ → ℝ := fun u => r ^ (n + 1) / (n.factorial : ℝ) * u ^ n * Real.exp (-(r * u))
  have hφ_eq : Set.EqOn (gammaPDFReal ((n + 1 : ℕ) : ℝ) r) φ (Set.Icc 0 t) := by
    intro u hu
    dsimp [gammaPDFReal, φ]
    rw [if_pos hu.1]
    have hGam : Real.Gamma ((n + 1 : ℕ) : ℝ) = (n.factorial : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Real.Gamma_nat_eq_factorial n
    have hrpow_u : u ^ (((n + 1 : ℕ) : ℝ) - 1) = u ^ n := by
      rw [show ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [hGam, hrpow_u, Real.rpow_natCast]
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_int : IntegrableOn φ (Set.Icc 0 t) volume :=
    hφ_cont.continuousOn.integrableOn_compact isCompact_Icc
  have h_eq_lin : ∫⁻ u in Set.Icc 0 t, gammaPDF ((n + 1 : ℕ) : ℝ) r u =
      ∫⁻ u in Set.Icc 0 t, ENNReal.ofReal (φ u) := by
    refine setLIntegral_congr_fun measurableSet_Icc fun u hu => ?_
    simp only [gammaPDF, hφ_eq hu]
  have hφ_nn : ∀ u ∈ Set.Icc 0 t, 0 ≤ φ u := fun u hu => by
    dsimp [φ]
    have := hu.1
    positivity
  have hφ_ind : ∫⁻ u in Set.Icc 0 t, ENNReal.ofReal (φ u) =
      ENNReal.ofReal (∫ u in Set.Icc 0 t, φ u) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hφ_int (ae_restrict_of_forall_mem measurableSet_Icc hφ_nn)]
  rw [h_eq_lin, hφ_ind, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc hφ_nn)]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
  let g : ℕ → ℝ → ℝ := fun m u => Real.exp (-(r * u)) * (r * u) ^ m / (m.factorial : ℝ)
  let F : ℝ → ℝ := fun u => 1 - ∑ m ∈ Finset.range (n + 1), g m u
  have hF0 : F 0 = 0 := by
    dsimp [F]
    rw [Finset.sum_range_succ']
    have hsum0 : ∑ k ∈ Finset.range n, g (k + 1) 0 = 0 := Finset.sum_eq_zero fun k _ => by
      dsimp [g]; simp
    have hg0 : g 0 0 = 1 := by dsimp [g]; simp
    rw [hsum0, hg0, zero_add, sub_self]
  have hg_deriv : ∀ (m : ℕ) (u : ℝ),
      HasDerivAt (g m) ((if m = 0 then 0 else r * g (m - 1) u) - r * g m u) u := by
    intro m u
    have hlin : HasDerivAt (fun x : ℝ => r * x) r u := by
      simpa using (hasDerivAt_id u).const_mul r
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-(r * x))) (Real.exp (-(r * u)) * (-r)) u :=
      hlin.fun_neg.exp
    cases m with
    | zero =>
      have hg0 : g 0 = fun x => Real.exp (-(r * x)) := by
        ext x; dsimp [g]; simp
      have h0 : (if (0 : ℕ) = 0 then 0 else r * g (0 - 1) u) - r * g 0 u =
          Real.exp (-(r * u)) * (-r) := by
        dsimp [g]; simp; ring
      rw [h0, hg0]
      exact hexp
    | succ m =>
      have hpow : HasDerivAt (fun x : ℝ => (r * x) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * (r * u) ^ m * r) u := by
        simpa using hlin.fun_pow (m + 1)
      have hmul := hexp.fun_mul hpow
      have hdiv := hmul.div_const ((m + 1).factorial : ℝ)
      have heq : (fun x => Real.exp (-(r * x)) * (r * x) ^ (m + 1) / ((m + 1).factorial : ℝ)) = g (m + 1) :=
        rfl
      rw [heq] at hdiv
      have hderiv_eq : ((Real.exp (-(r * u)) * (-r)) * (r * u) ^ (m + 1) +
            Real.exp (-(r * u)) * (((m + 1 : ℕ) : ℝ) * (r * u) ^ m * r)) /
              ((m + 1).factorial : ℝ) =
          (if m + 1 = 0 then 0 else r * g (m + 1 - 1) u) - r * g (m + 1) u := by
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        dsimp [g]
        have hfac : ((m + 1).factorial : ℝ) = (m.factorial : ℝ) * ((m + 1 : ℕ) : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hmfac : (m.factorial : ℝ) ≠ 0 := by positivity
        rw [hfac]
        field_simp [hm1, hmfac]
        ring
      rwa [hderiv_eq] at hdiv
  have hsum_deriv : ∀ (k : ℕ) (u : ℝ),
      HasDerivAt (fun x => ∑ m ∈ Finset.range (k + 1), g m x) (-(r * g k u)) u := by
    intro k u
    induction k with
    | zero =>
      have h0 := hg_deriv 0 u
      simpa using h0
    | succ k ih =>
      have hstep : (fun x => ∑ m ∈ Finset.range (k + 2), g m x) =
          fun x => (∑ m ∈ Finset.range (k + 1), g m x) + g (k + 1) x := by
        ext x; rw [Finset.sum_range_succ]
      rw [hstep]
      have hadd := ih.fun_add (hg_deriv (k + 1) u)
      have heq : -(r * g k u) + ((if k + 1 = 0 then 0 else r * g (k + 1 - 1) u) - r * g (k + 1) u) =
          -(r * g (k + 1) u) := by
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        ring
      rwa [heq] at hadd
  have hF_deriv : ∀ u ∈ Set.uIcc 0 t, HasDerivAt F (φ u) u := by
    intro u _
    have h := (hasDerivAt_const u (1 : ℝ)).fun_sub (hsum_deriv n u)
    have hφ_u : 0 - -(r * g n u) = φ u := by
      dsimp [φ, g]
      rw [mul_pow, pow_succ]
      ring
    rwa [hφ_u] at h
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hφ_cont.intervalIntegrable 0 t)
  rw [hFTC, hF0, sub_zero]

private lemma sum_exp_eq_gamma {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n))
    (hind : iIndepFun X P) (r : ℝ) (hr : 0 < r) (hlaw : ∀ n, P.map (X n) = expMeasure r)
    (m : ℕ) (hm : 1 ≤ m) :
    P.map (fun ω => ∑ i ∈ Finset.range m, X i ω) = gammaMeasure (m : ℝ) r := by
  induction m, hm using Nat.le_induction with
  | base =>
    have heq : (fun ω => ∑ i ∈ Finset.range 1, X i ω) = X 0 := by
      ext ω
      simp
    rw [heq, hlaw 0, expMeasure, Nat.cast_one]
  | succ m hm ih =>
    let S : Ω → ℝ := fun ω => ∑ i ∈ Finset.range m, X i ω
    have hS_meas : Measurable S := Finset.measurable_sum _ fun i _ => hX i
    have hInd : IndepFun S (X m) P := by
      have h := hind.indepFun_finsetSum_of_notMem hX (Finset.notMem_range_self (n := m))
      have hSeq : (∑ j ∈ Finset.range m, X j) = S := by ext ω; simp [S]
      rwa [hSeq] at h
    have hprod : P.map (fun ω => (S ω, X m ω)) = (P.map S).prod (P.map (X m)) :=
      (indepFun_iff_map_prod_eq_prod_map_map hS_meas.aemeasurable (hX m).aemeasurable).mp hInd
    have hsum_eq : (fun ω => ∑ i ∈ Finset.range (m + 1), X i ω) =
        (fun p : ℝ × ℝ => p.1 + p.2) ∘ (fun ω => (S ω, X m ω)) := by
      ext ω
      simp [S, Finset.sum_range_succ]
    have hadd_meas : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
    rw [hsum_eq, ← Measure.map_map hadd_meas (hS_meas.prodMk (hX m)), hprod, ih, hlaw m]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact gammaMeasure_add_exp k r hr

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ₁ μ₂ : ℝ) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (U G : ℕ → Ω → ℝ)
    (hU : ∀ n, Measurable (U n)) (hG : ∀ n, Measurable (G n))
    (hind : iIndepFun (fun i : Fin 2 × ℕ => ![U, G] i.1 i.2) P)
    (hlawU : ∀ n, P.map (U n) = expMeasure μ₁) (hlawG : ∀ n, P.map (G n) = expMeasure μ₂)
    (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (t : ℝ) (ht : 0 ≤ t) :
    P.map (fun ω => ∑ i ∈ Finset.range x, U i ω) = gammaMeasure (x : ℝ) μ₁ ∧
    P.map (fun ω => ∑ i ∈ Finset.range y, G i ω) = gammaMeasure (y : ℝ) μ₂ ∧
    (P {ω | max (∑ i ∈ Finset.range x, U i ω) (∑ i ∈ Finset.range y, G i ω) ≤ t}).toReal =
      (P {ω | ∑ i ∈ Finset.range x, U i ω ≤ t}).toReal *
        (P {ω | ∑ i ∈ Finset.range y, G i ω ≤ t}).toReal ∧
    (P {ω | ∑ i ∈ Finset.range x, U i ω ≤ t}).toReal =
      1 - ∑ m ∈ Finset.range x, Real.exp (-(μ₁ * t)) * (μ₁ * t) ^ m / (m.factorial : ℝ) ∧
    (P {ω | ∑ i ∈ Finset.range y, G i ω ≤ t}).toReal =
      1 - ∑ n ∈ Finset.range y, Real.exp (-(μ₂ * t)) * (μ₂ * t) ^ n / (n.factorial : ℝ) ∧
    (P {ω | max (∑ i ∈ Finset.range x, U i ω) (∑ i ∈ Finset.range y, G i ω) ≤ t}).toReal =
      (1 - ∑ m ∈ Finset.range x, Real.exp (-(μ₁ * t)) * (μ₁ * t) ^ m / (m.factorial : ℝ)) *
        (1 - ∑ n ∈ Finset.range y, Real.exp (-(μ₂ * t)) * (μ₂ * t) ^ n / (n.factorial : ℝ)) ∧
    (((gammaMeasure (x : ℝ) μ₁).prod (gammaMeasure (y : ℝ) μ₂))
        {p : ℝ × ℝ | max p.1 p.2 ≤ t}).toReal =
      (1 - ∑ m ∈ Finset.range x, Real.exp (-(μ₁ * t)) * (μ₁ * t) ^ m / (m.factorial : ℝ)) *
        (1 - ∑ n ∈ Finset.range y, Real.exp (-(μ₂ * t)) * (μ₂ * t) ^ n / (n.factorial : ℝ)) := by
  have : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    have h := congr_arg (fun μ : Measure ℝ => μ Set.univ) (hlawU 0)
    rw [Measure.map_apply (hU 0) MeasurableSet.univ, Set.preimage_univ] at h
    have : IsProbabilityMeasure (expMeasure μ₁) := isProbabilityMeasure_expMeasure hμ₁
    simpa [measure_univ] using h
  have hU_ind : iIndepFun U P :=
    hind.precomp (g := fun n : ℕ => ((0 : Fin 2), n)) fun a b h => by
      simpa using congr_arg Prod.snd h
  have hG_ind : iIndepFun G P :=
    hind.precomp (g := fun n : ℕ => ((1 : Fin 2), n)) fun a b h => by
      simpa using congr_arg Prod.snd h
  have hlaw_S1 : P.map (fun ω => ∑ i ∈ Finset.range x, U i ω) = gammaMeasure (x : ℝ) μ₁ :=
    sum_exp_eq_gamma P U hU hU_ind μ₁ hμ₁ hlawU x hx
  have hlaw_S2 : P.map (fun ω => ∑ i ∈ Finset.range y, G i ω) = gammaMeasure (y : ℝ) μ₂ :=
    sum_exp_eq_gamma P G hG hG_ind μ₂ hμ₂ hlawG y hy
  let S₁ : Ω → ℝ := fun ω => ∑ i ∈ Finset.range x, U i ω
  let S₂ : Ω → ℝ := fun ω => ∑ i ∈ Finset.range y, G i ω
  have hS1_meas : Measurable S₁ := Finset.measurable_sum _ fun i _ => hU i
  have hS2_meas : Measurable S₂ := Finset.measurable_sum _ fun i _ => hG i
  have hInd_S12 : IndepFun S₁ S₂ P := by
    let idx1 : Finset (Fin 2 × ℕ) := (Finset.range x).image (fun n => ((0 : Fin 2), n))
    let idx2 : Finset (Fin 2 × ℕ) := (Finset.range y).image (fun n => ((1 : Fin 2), n))
    have hdisj : Disjoint idx1 idx2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨b, _, h⟩
      have hfst := congr_arg Prod.fst h
      simp at hfst
    have hUG : ∀ i : Fin 2 × ℕ, Measurable (![U, G] i.1 i.2) := fun ⟨a, k⟩ =>
      match a with
      | ⟨0, _⟩ => hU k
      | ⟨1, _⟩ => hG k
    have hfin := hind.indepFun_finset idx1 idx2 hdisj hUG
    let φ₁ : (idx1 → ℝ) → ℝ := fun f => ∑ i : Fin x,
      f ⟨((0 : Fin 2), i.val), Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩⟩
    let φ₂ : (idx2 → ℝ) → ℝ := fun f => ∑ j : Fin y,
      f ⟨((1 : Fin 2), j.val), Finset.mem_image.mpr ⟨j.val, Finset.mem_range.mpr j.isLt, rfl⟩⟩
    have hφ₁ : Measurable φ₁ := Finset.measurable_sum _ fun i _ => measurable_pi_apply _
    have hφ₂ : Measurable φ₂ := Finset.measurable_sum _ fun j _ => measurable_pi_apply _
    have hcomp := hfin.comp hφ₁ hφ₂
    have heq1 : φ₁ ∘ (fun ω (i : idx1) => ![U, G] i.1.1 i.1.2 ω) = S₁ := by
      ext ω
      dsimp [φ₁, S₁]
      exact Fin.sum_univ_eq_sum_range (fun i => U i ω) x
    have heq2 : φ₂ ∘ (fun ω (j : idx2) => ![U, G] j.1.1 j.1.2 ω) = S₂ := by
      ext ω
      dsimp [φ₂, S₂]
      exact Fin.sum_univ_eq_sum_range (fun j => G j ω) y
    rwa [heq1, heq2] at hcomp
  have hcdf1 : (P {ω | S₁ ω ≤ t}).toReal =
      1 - ∑ m ∈ Finset.range x, Real.exp (-(μ₁ * t)) * (μ₁ * t) ^ m / (m.factorial : ℝ) := by
    have h1 : P {ω | S₁ ω ≤ t} = (P.map S₁) (Set.Iic t) :=
      (Measure.map_apply hS1_meas measurableSet_Iic).symm
    rw [h1, hlaw_S1]
    exact gammaMeasure_Iic_toReal x hx μ₁ hμ₁ t ht
  have hcdf2 : (P {ω | S₂ ω ≤ t}).toReal =
      1 - ∑ n ∈ Finset.range y, Real.exp (-(μ₂ * t)) * (μ₂ * t) ^ n / (n.factorial : ℝ) := by
    have h2 : P {ω | S₂ ω ≤ t} = (P.map S₂) (Set.Iic t) :=
      (Measure.map_apply hS2_meas measurableSet_Iic).symm
    rw [h2, hlaw_S2]
    exact gammaMeasure_Iic_toReal y hy μ₂ hμ₂ t ht
  have hprod_map : P.map (fun ω => (S₁ ω, S₂ ω)) =
      (gammaMeasure (x : ℝ) μ₁).prod (gammaMeasure (y : ℝ) μ₂) := by
    have h := (indepFun_iff_map_prod_eq_prod_map_map hS1_meas.aemeasurable hS2_meas.aemeasurable).mp hInd_S12
    rwa [hlaw_S1, hlaw_S2] at h
  have hpre_max : {ω | max (S₁ ω) (S₂ ω) ≤ t} =
      (fun ω => (S₁ ω, S₂ ω)) ⁻¹' (Set.Iic t ×ˢ Set.Iic t) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_Iic, max_le_iff]
  have hmax_prod_set : {p : ℝ × ℝ | max p.1 p.2 ≤ t} = Set.Iic t ×ˢ Set.Iic t := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Iic, max_le_iff]
  have hpart7 : (((gammaMeasure (x : ℝ) μ₁).prod (gammaMeasure (y : ℝ) μ₂))
      {p : ℝ × ℝ | max p.1 p.2 ≤ t}).toReal =
      (1 - ∑ m ∈ Finset.range x, Real.exp (-(μ₁ * t)) * (μ₁ * t) ^ m / (m.factorial : ℝ)) *
        (1 - ∑ n ∈ Finset.range y, Real.exp (-(μ₂ * t)) * (μ₂ * t) ^ n / (n.factorial : ℝ)) := by
    have : IsProbabilityMeasure (gammaMeasure (x : ℝ) μ₁) :=
      isProbabilityMeasure_gammaMeasure (by positivity) hμ₁
    have : IsProbabilityMeasure (gammaMeasure (y : ℝ) μ₂) :=
      isProbabilityMeasure_gammaMeasure (by positivity) hμ₂
    rw [hmax_prod_set, Measure.prod_prod, ENNReal.toReal_mul,
      gammaMeasure_Iic_toReal x hx μ₁ hμ₁ t ht, gammaMeasure_Iic_toReal y hy μ₂ hμ₂ t ht]
  have hpart3 : (P {ω | max (S₁ ω) (S₂ ω) ≤ t}).toReal =
      (P {ω | S₁ ω ≤ t}).toReal * (P {ω | S₂ ω ≤ t}).toReal := by
    rw [hpre_max, ← Measure.map_apply (hS1_meas.prodMk hS2_meas) (measurableSet_Iic.prod measurableSet_Iic),
      hprod_map, ← hmax_prod_set, hpart7, hcdf1, hcdf2]
  have hpart6 : (P {ω | max (S₁ ω) (S₂ ω) ≤ t}).toReal =
      (1 - ∑ m ∈ Finset.range x, Real.exp (-(μ₁ * t)) * (μ₁ * t) ^ m / (m.factorial : ℝ)) *
        (1 - ∑ n ∈ Finset.range y, Real.exp (-(μ₂ * t)) * (μ₂ * t) ^ n / (n.factorial : ℝ)) := by
    rw [hpart3, hcdf1, hcdf2]
  exact ⟨hlaw_S1, hlaw_S2, hpart3, hcdf1, hcdf2, hpart6, hpart7⟩
