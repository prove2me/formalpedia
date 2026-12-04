-- Prove2me | solution 1 for LL_WindowLineGrid1201.line_grid_three
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-04T18:34:50.352725+00:00
-- url     : https://prove2.me/submissions/8cb5b1b1-cb4a-4e9c-bf16-ab5730ba3067

import Mathlib

open Complex Set

section LineGrid3Helpers

open Real MeasureTheory Filter Topology


private noncomputable def bern1 (u : ℝ) : ℝ := u - 1 / 2
private noncomputable def bern2 (u : ℝ) : ℝ := (u ^ 2 - u + 1 / 6) / 2
private noncomputable def bern3 (u : ℝ) : ℝ := (u ^ 3 - 3 / 2 * u ^ 2 + 1 / 2 * u) / 6
private noncomputable def bern4 (u : ℝ) : ℝ := (u ^ 4 - 2 * u ^ 3 + u ^ 2 - 1 / 30) / 24

private lemma abs_bern4_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : |bern4 u| ≤ 1 / 720 := by
  set t : ℝ := u * (1 - u)
  have ht0 : 0 ≤ t := mul_nonneg hu0 (by linarith)
  have ht1 : t ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hb : bern4 u = (t ^ 2 - 1 / 30) / 24 := by unfold bern4; dsimp only [t]; ring
  rw [hb, abs_le]; constructor <;> nlinarith [sq_nonneg t]

private lemma hasDerivAt_ofReal_add_cpow {c u : ℝ} (hcu : 0 < c + u) (z : ℂ) :
    HasDerivAt (fun t : ℝ => ((c + t : ℝ) : ℂ) ^ z) (z * ((c + u : ℝ) : ℂ) ^ (z - 1)) u := by
  have h1 : HasDerivAt (fun t : ℝ => c + t) 1 u := by simpa using (hasDerivAt_id u).const_add c
  have hslit : ((c + u : ℝ) : ℂ) ∈ Complex.slitPlane := Or.inl (by simp [hcu])
  have h2 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ z) (z * ((c + u : ℝ) : ℂ) ^ (z - 1)) (c + u) := by
    simpa using ((hasDerivAt_id ((c + u : ℝ) : ℂ)).cpow_const hslit).comp_ofReal
  simpa [Function.comp_def] using h2.scomp u h1

private lemma hasDerivAt_bern1 (u : ℝ) : HasDerivAt bern1 1 u := by
  unfold bern1; simpa using (hasDerivAt_id u).sub_const (1 / 2 : ℝ)

private lemma hasDerivAt_bern2 (u : ℝ) : HasDerivAt bern2 (bern1 u) u := by
  unfold bern2 bern1
  exact ((((hasDerivAt_pow 2 u).sub (hasDerivAt_id u)).add_const (1 / 6 : ℝ)).div_const 2).congr_deriv (by ring)

private lemma hasDerivAt_bern3 (u : ℝ) : HasDerivAt bern3 (bern2 u) u := by
  unfold bern3 bern2
  have h := ((((hasDerivAt_pow 3 u).sub ((hasDerivAt_pow 2 u).const_mul (3 / 2 : ℝ))).add
    ((hasDerivAt_id u).const_mul (1 / 2 : ℝ))).div_const 6)
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_bern4 (u : ℝ) : HasDerivAt bern4 (bern3 u) u := by
  unfold bern4 bern3
  have h := (((((hasDerivAt_pow 4 u).sub ((hasDerivAt_pow 3 u).const_mul (2 : ℝ))).add
    (hasDerivAt_pow 2 u)).sub_const (1 / 30 : ℝ)).div_const 24)
  exact h.congr_deriv (by ring)

private lemma em4_unit_step {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : s ≠ 1) :
    (c : ℂ) ^ (-s) =
      ((c : ℂ) ^ (1 - s) - ((c + 1 : ℝ) : ℂ) ^ (1 - s)) / (s - 1) +
      ((c : ℂ) ^ (-s) - ((c + 1 : ℝ) : ℂ) ^ (-s)) / 2 +
      s * ((c : ℂ) ^ (-s - 1) - ((c + 1 : ℝ) : ℂ) ^ (-s - 1)) / 12 -
      s * (s + 1) * (s + 2) * ((c : ℂ) ^ (-s - 3) - ((c + 1 : ℝ) : ℂ) ^ (-s - 3)) / 720 -
      s * (s + 1) * (s + 2) * (s + 3) *
        ∫ u in (0 : ℝ)..1, (bern4 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-s - 4) := by
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  let p1 := s
  let p2 := s * (s + 1)
  let p3 := s * (s + 1) * (s + 2)
  let p4 := s * (s + 1) * (s + 2) * (s + 3)
  let G : ℝ → ℂ := fun u =>
    -(((c + u : ℝ) : ℂ) ^ (1 - s)) / (s - 1) -
    (bern1 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-s) -
    p1 * (bern2 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-s - 1) -
    p2 * (bern3 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-s - 2) -
    p3 * (bern4 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-s - 3)
  let g : ℝ → ℂ := fun u => p4 * ((bern4 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-s - 4))
  have hG : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt G (g u) u := by
    intro u hu
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hcu : 0 < c + u := by linarith [hu.1]
    have hd0 := (hasDerivAt_ofReal_add_cpow hcu (1 - s)).neg.div_const (s - 1)
    have hd1 := (hasDerivAt_bern1 u).ofReal_comp.mul (hasDerivAt_ofReal_add_cpow hcu (-s))
    have hd2 := (((hasDerivAt_bern2 u).ofReal_comp).const_mul p1).mul (hasDerivAt_ofReal_add_cpow hcu (-s - 1))
    have hd3 := (((hasDerivAt_bern3 u).ofReal_comp).const_mul p2).mul (hasDerivAt_ofReal_add_cpow hcu (-s - 2))
    have hd4 := (((hasDerivAt_bern4 u).ofReal_comp).const_mul p3).mul (hasDerivAt_ofReal_add_cpow hcu (-s - 3))
    have htot := (((hd0.sub hd1).sub hd2).sub hd3).sub hd4
    have he1 : 1 - s - 1 = -s := by ring
    have he2 : -s - 1 - 1 = -s - 2 := by ring
    have he3 : -s - 2 - 1 = -s - 3 := by ring
    have he4 : -s - 3 - 1 = -s - 4 := by ring
    rw [he1, he2, he3, he4] at htot
    refine htot.congr_deriv ?_
    simp only [g, p1, p2, p3, p4, Complex.ofReal_one, one_mul]
    field_simp [hs1]
    ring
  have hint : IntervalIntegrable g volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul ?_ ?_)
    · exact Complex.continuous_ofReal.comp_continuousOn (by unfold bern4; fun_prop)
    · intro u hu
      have hcu : 0 < c + u := by linarith [hu.1]
      exact (hasDerivAt_ofReal_add_cpow hcu (-s - 4)).continuousAt.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint
  have hmul : ∫ u in (0 : ℝ)..1, g u =
      p4 * ∫ u in (0 : ℝ)..1, (bern4 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-s - 4) :=
    intervalIntegral.integral_const_mul _ _
  rw [hmul] at hftc
  have hb1_0 : bern1 0 = -1 / 2 := by unfold bern1; norm_num
  have hb1_1 : bern1 1 = 1 / 2 := by unfold bern1; norm_num
  have hb2_0 : bern2 0 = 1 / 12 := by unfold bern2; norm_num
  have hb2_1 : bern2 1 = 1 / 12 := by unfold bern2; norm_num
  have hb3_0 : bern3 0 = 0 := by unfold bern3; norm_num
  have hb3_1 : bern3 1 = 0 := by unfold bern3; norm_num
  have hb4_0 : bern4 0 = -1 / 720 := by unfold bern4; norm_num
  have hb4_1 : bern4 1 = -1 / 720 := by unfold bern4; norm_num
  have hG1 : G 1 =
      -(((c + 1 : ℝ) : ℂ) ^ (1 - s)) / (s - 1) - (1 / 2 : ℂ) * ((c + 1 : ℝ) : ℂ) ^ (-s) -
      p1 * (1 / 12 : ℂ) * ((c + 1 : ℝ) : ℂ) ^ (-s - 1) +
      p3 * (1 / 720 : ℂ) * ((c + 1 : ℝ) : ℂ) ^ (-s - 3) := by
    simp only [G, hb1_1, hb2_1, hb3_1, hb4_1]; push_cast; ring
  have hG0 : G 0 =
      -((c : ℂ) ^ (1 - s)) / (s - 1) + (1 / 2 : ℂ) * (c : ℂ) ^ (-s) -
      p1 * (1 / 12 : ℂ) * (c : ℂ) ^ (-s - 1) +
      p3 * (1 / 720 : ℂ) * (c : ℂ) ^ (-s - 3) := by
    simp only [G, add_zero, hb1_0, hb2_0, hb3_0, hb4_0]; push_cast; ring
  rw [hG1, hG0] at hftc
  rw [hftc]
  dsimp only [p1, p3, p4]
  ring

private noncomputable def em4Term (α : ℝ) (m : ℕ) (s : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..1, (bern4 u : ℂ) * ((((m : ℝ) + 1 + α) + u : ℝ) : ℂ) ^ (-s - 4)

private noncomputable def em4Sum (α : ℝ) (s : ℂ) : ℂ := ∑' m : ℕ, em4Term α m s

private lemma em4Term_norm_le_param {α : ℝ} (hα : 0 < α) (m : ℕ) {s : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hre : δ ≤ s.re) :
    ‖em4Term α m s‖ ≤
      (((m : ℝ) + 1 + α) ^ (-δ - 3) - (((m + 1 : ℕ) : ℝ) + 1 + α) ^ (-δ - 3)) /
        (720 * (δ + 3)) := by
  set c : ℝ := (m : ℝ) + 1 + α
  have hbound : ∀ u ∈ Ioc (0 : ℝ) 1,
      ‖(bern4 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-s - 4)‖ ≤ (1 / 720 : ℝ) * (c + u) ^ (-δ - 4) := by
    intro u hu
    have hcu1 : 1 ≤ c + u := by simp only [c]; linarith [hu.1, Nat.cast_nonneg (α := ℝ) m]
    have hcu : 0 < c + u := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hcu]
    have hre' : (-s - 4).re = -s.re - 4 := by simp
    rw [hre']
    have hrp : (c + u) ^ (-s.re - 4) ≤ (c + u) ^ (-δ - 4) :=
      Real.rpow_le_rpow_of_exponent_le hcu1 (by linarith)
    exact mul_le_mul (abs_bern4_le hu.1.le hu.2) hrp (Real.rpow_nonneg hcu.le _) (by norm_num)
  have hint_g : IntervalIntegrable (fun u : ℝ => (1 / 720 : ℝ) * (c + u) ^ (-δ - 4)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine ContinuousOn.mul continuousOn_const ?_
    intro u hu
    have hcu : 0 < c + u := by simp only [c]; linarith [hu.1, Nat.cast_nonneg (α := ℝ) m]
    exact ((Real.continuousAt_rpow_const (c + u) (-δ - 4) (Or.inl hcu.ne')).comp
      (continuousAt_const.add continuousAt_id)).continuousWithinAt
  have hle := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0 : ℝ) ≤ 1)
    (Eventually.of_forall hbound) hint_g
  have hftc : ∫ u in (0 : ℝ)..1, (1 / 720 : ℝ) * (c + u) ^ (-δ - 4) =
      (c ^ (-δ - 3) - (c + 1) ^ (-δ - 3)) / (720 * (δ + 3)) := by
    let F : ℝ → ℝ := fun u => -(c + u) ^ (-δ - 3) / (720 * (δ + 3))
    have hF : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt F ((1 / 720 : ℝ) * (c + u) ^ (-δ - 4)) u := by
      intro u hu
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      have hcu : 0 < c + u := by simp only [c]; linarith [hu.1, Nat.cast_nonneg (α := ℝ) m]
      have h1' : HasDerivAt (fun t : ℝ => c + t) 1 u := by simpa using (hasDerivAt_id u).const_add c
      have h2 := ((h1'.rpow_const (p := -δ - 3) (Or.inl hcu.ne')).neg).div_const (720 * (δ + 3))
      exact h2.congr_deriv (by
        have hne : δ + 3 ≠ 0 := by linarith
        have hexp : -δ - 3 - 1 = -δ - 4 := by ring
        rw [hexp]; field_simp [hne]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_g]; simp only [F, add_zero]; ring
  have hc1 : c + 1 = ((m + 1 : ℕ) : ℝ) + 1 + α := by simp only [c]; push_cast; ring
  rw [hftc, hc1] at hle
  exact hle

private lemma em4Term_norm_le {α : ℝ} (hα : 0 < α) (m : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖em4Term α m s‖ ≤
      (((m : ℝ) + 1 + α) ^ (-s.re - 3) - (((m + 1 : ℕ) : ℝ) + 1 + α) ^ (-s.re - 3)) /
        (720 * (s.re + 3)) :=
  em4Term_norm_le_param hα m hs le_rfl

private lemma continuousOn_log_add {c : ℝ} (hc : 0 < c) :
    ContinuousOn (fun u : ℝ => Complex.log ((c + u : ℝ) : ℂ)) (uIcc (0 : ℝ) 1) := by
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hreal : ContinuousOn (fun u : ℝ => ((Real.log (c + u) : ℝ) : ℂ)) (Icc (0 : ℝ) 1) := by
    intro u hu
    have hcu : 0 < c + u := by linarith [hu.1]
    exact (Complex.continuous_ofReal.continuousAt.comp
      ((Real.continuousAt_log hcu.ne').comp (continuousAt_const.add continuousAt_id))).continuousWithinAt
  exact hreal.congr fun u hu => by
    have hcu : 0 < c + u := by linarith [hu.1]
    exact (Complex.ofReal_log hcu.le).symm

private lemma em4Term_differentiable {α : ℝ} (hα : 0 < α) (m : ℕ) :
    Differentiable ℂ (em4Term α m) := by
  intro s₀
  set c : ℝ := (m : ℝ) + 1 + α
  have hc1 : 1 ≤ c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hc : 0 < c := by linarith
  let F : ℂ → ℝ → ℂ := fun s u => (bern4 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-s - 4)
  let F' : ℂ → ℝ → ℂ := fun s u => -(F s u) * Complex.log ((c + u : ℝ) : ℂ)
  have hcont_F : ∀ s : ℂ, ContinuousOn (F s) (uIcc (0 : ℝ) 1) := by
    intro s
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn (by unfold bern4; fun_prop)) ?_
    intro u hu
    have hcu : 0 < c + u := by linarith [hu.1]
    exact (hasDerivAt_ofReal_add_cpow hcu (-s - 4)).continuousAt.continuousWithinAt
  have hcont_F' : ContinuousOn (F' s₀) (uIcc (0 : ℝ) 1) :=
    (hcont_F s₀).neg.mul (continuousOn_log_add hc)
  let B : ℝ := max (c ^ (-(s₀.re - 1) - 4)) ((c + 1) ^ (-(s₀.re - 1) - 4))
  let L : ℝ := Real.log (c + 1)
  have hsub : uIoc (0 : ℝ) 1 ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1), uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Ioc_subset_Icc_self
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball s₀ 1) (Metric.ball_mem_nhds s₀ zero_lt_one)
    (F := F) (F' := F') (bound := fun _ => B * L)
    (Eventually.of_forall fun s => ((hcont_F s).aestronglyMeasurable measurableSet_uIcc).mono_measure
      (Measure.restrict_mono hsub le_rfl))
    ((hcont_F s₀).intervalIntegrable)
    ((hcont_F'.aestronglyMeasurable measurableSet_uIcc).mono_measure
      (Measure.restrict_mono hsub le_rfl))
    (Eventually.of_forall fun u hu s hs => by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      have hcu1 : 1 ≤ c + u := by linarith [hu.1]
      have hcu : 0 < c + u := by linarith
      have hcu_lo : c ≤ c + u := by linarith [hu.1]
      have hcu_hi : c + u ≤ c + 1 := by linarith [hu.2]
      have hre_lo : s₀.re - 1 ≤ s.re := by
        have hd : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
        have hlt : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using hs
        linarith [(abs_le.mp (hd.trans hlt.le)).1]
      have hbern : ‖(bern4 u : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; linarith [abs_bern4_le hu.1.le hu.2]
      have hlog : ‖Complex.log ((c + u : ℝ) : ℂ)‖ ≤ L := by
        rw [← Complex.ofReal_log hcu.le, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_nonneg hcu1)]
        exact Real.log_le_log hcu hcu_hi
      have hpow : ‖((c + u : ℝ) : ℂ) ^ (-s - 4)‖ ≤ B := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hcu]
        have hre : (-s - 4).re = -s.re - 4 := by simp
        rw [hre]
        have h1 : (c + u) ^ (-s.re - 4) ≤ (c + u) ^ (-(s₀.re - 1) - 4) :=
          Real.rpow_le_rpow_of_exponent_le hcu1 (by linarith)
        rcases le_or_gt (0 : ℝ) (-(s₀.re - 1) - 4) with he | he
        · exact h1.trans (le_trans (Real.rpow_le_rpow hcu.le hcu_hi he) (le_max_right _ _))
        · exact h1.trans (le_trans (Real.rpow_le_rpow_of_nonpos hc hcu_lo he.le) (le_max_left _ _))
      simp only [F', F, norm_mul, norm_neg]
      have h1 : ‖(bern4 u : ℂ)‖ * ‖((c + u : ℝ) : ℂ) ^ (-s - 4)‖ ≤ 1 * B :=
        mul_le_mul hbern hpow (norm_nonneg _) zero_le_one
      have h2 := mul_le_mul h1 hlog (norm_nonneg _) (by linarith [le_trans (norm_nonneg _) hpow])
      linarith)
    (intervalIntegrable_const (μ := volume))
    (Eventually.of_forall fun u hu s _ => by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      have hcu : 0 < c + u := by linarith [hu.1]
      have hcuC : ((c + u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcu.ne'
      have hd_exp : HasDerivAt (fun w : ℂ => -w - 4) (-1 : ℂ) s := by
        simpa using (hasDerivAt_id s).neg.sub_const (4 : ℂ)
      have hd_pow := hd_exp.const_cpow (Or.inl hcuC)
      have hd_mul := hd_pow.const_mul (bern4 u : ℂ)
      exact hd_mul.congr_deriv (by dsimp only [F', F]; ring))
  exact hres.2.differentiableAt

private lemma telescoping_rpow_hasSum {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    HasSum (fun m : ℕ => (((m : ℝ) + a) ^ (-σ) - (((m + 1 : ℕ) : ℝ) + a) ^ (-σ))) (a ^ (-σ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hsum : ∀ M : ℕ, ∑ m ∈ Finset.range M,
        (((m : ℝ) + a) ^ (-σ) - (((m + 1 : ℕ) : ℝ) + a) ^ (-σ)) =
        a ^ (-σ) - ((M : ℝ) + a) ^ (-σ) := by
      intro M; induction M with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    simp_rw [hsum]
    have ht : Tendsto (fun M : ℕ => ((M : ℝ) + a) ^ (-σ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℕ => (M : ℝ) + a) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact (tendsto_rpow_neg_atTop hσ).comp h1
    simpa using tendsto_const_nhds.sub ht
  · intro m
    have hm : 0 < (m : ℝ) + a := by positivity
    have hle : (m : ℝ) + a ≤ ((m + 1 : ℕ) : ℝ) + a := by push_cast; linarith
    linarith [Real.rpow_le_rpow_of_nonpos hm hle (by linarith : -σ ≤ 0)]

private lemma em4Sum_summable {α : ℝ} (hα : 0 < α) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun m : ℕ => em4Term α m s) := by
  refine Summable.of_norm_bounded (g := fun m : ℕ =>
      (((m : ℝ) + 1 + α) ^ (-s.re - 3) - (((m + 1 : ℕ) : ℝ) + 1 + α) ^ (-s.re - 3)) /
        (720 * (s.re + 3))) ?_ (fun m => em4Term_norm_le hα m hs)
  have hts := (telescoping_rpow_hasSum (a := 1 + α) (σ := s.re + 3)
    (by positivity) (by linarith)).div_const (720 * (s.re + 3))
  refine hts.summable.congr fun m => ?_
  have hm1 : (m : ℝ) + (1 + α) = (m : ℝ) + 1 + α := by ring
  have hm2 : ((m + 1 : ℕ) : ℝ) + (1 + α) = ((m + 1 : ℕ) : ℝ) + 1 + α := by ring
  have he : -(s.re + 3) = -s.re - 3 := by ring
  rw [hm1, hm2, he]

private lemma em4Sum_norm_le {α : ℝ} (hα : 0 < α) {s : ℂ} (hs : 0 < s.re) :
    ‖em4Sum α s‖ ≤ (1 + α) ^ (-s.re - 3) / (720 * (s.re + 3)) := by
  have hts := (telescoping_rpow_hasSum (a := 1 + α) (σ := s.re + 3)
    (by positivity) (by linarith)).div_const (720 * (s.re + 3))
  have he : -(s.re + 3) = -s.re - 3 := by ring
  rw [he] at hts
  have hts' : HasSum (fun m : ℕ =>
      (((m : ℝ) + 1 + α) ^ (-s.re - 3) - (((m + 1 : ℕ) : ℝ) + 1 + α) ^ (-s.re - 3)) /
        (720 * (s.re + 3)))
      ((1 + α) ^ (-s.re - 3) / (720 * (s.re + 3))) := by
    refine hts.congr_fun fun m => ?_
    have hm1 : (m : ℝ) + (1 + α) = (m : ℝ) + 1 + α := by ring
    have hm2 : ((m + 1 : ℕ) : ℝ) + (1 + α) = ((m + 1 : ℕ) : ℝ) + 1 + α := by ring
    rw [hm1, hm2]
  have hs1 := (em4Sum_summable hα hs).norm
  have hle1 : ‖em4Sum α s‖ ≤ ∑' m : ℕ, ‖em4Term α m s‖ := norm_tsum_le_tsum_norm hs1
  have hle2 : (∑' m : ℕ, ‖em4Term α m s‖) ≤ ∑' m : ℕ,
      (((m : ℝ) + 1 + α) ^ (-s.re - 3) - (((m + 1 : ℕ) : ℝ) + 1 + α) ^ (-s.re - 3)) /
        (720 * (s.re + 3)) :=
    hs1.tsum_le_tsum (fun m => em4Term_norm_le hα m hs) hts'.summable
  exact (hle1.trans hle2).trans_eq hts'.tsum_eq

private lemma em4Sum_differentiableAt {α : ℝ} (hα : 0 < α) {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    DifferentiableAt ℂ (em4Sum α) s₀ := by
  set δ : ℝ := s₀.re / 2
  set U : Set ℂ := {w : ℂ | δ < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hsU : s₀ ∈ U := by dsimp [U, δ]; linarith
  let u : ℕ → ℝ := fun m =>
    (((m : ℝ) + 1 + α) ^ (-δ - 3) - (((m + 1 : ℕ) : ℝ) + 1 + α) ^ (-δ - 3)) / (720 * (δ + 3))
  have hu : Summable u := by
    have hts := (telescoping_rpow_hasSum (a := 1 + α) (σ := δ + 3)
      (by positivity) (by dsimp [δ]; linarith)).div_const (720 * (δ + 3))
    refine hts.summable.congr fun m => ?_
    have hm1 : (m : ℝ) + (1 + α) = (m : ℝ) + 1 + α := by ring
    have hm2 : ((m + 1 : ℕ) : ℝ) + (1 + α) = ((m + 1 : ℕ) : ℝ) + 1 + α := by ring
    have he : -(δ + 3) = -δ - 3 := by ring
    dsimp only [u]; rw [hm1, hm2, he]
  have hdiff : ∀ m : ℕ, DifferentiableOn ℂ (em4Term α m) U := fun m w _ =>
    (em4Term_differentiable hα m w).differentiableWithinAt
  have hdom : ∀ (m : ℕ) (w : ℂ), w ∈ U → ‖em4Term α m w‖ ≤ u m := fun m w hw =>
    em4Term_norm_le_param hα m (by dsimp [δ]; linarith) hw.le
  exact (Complex.differentiableOn_tsum_of_summable_norm hu hdiff hU_open hdom).differentiableAt
    (hU_open.mem_nhds hsU)

private lemma isPreconnected_rightHalf_compl_one :
    IsPreconnected ({w : ℂ | 0 < w.re ∧ w ≠ 1}) := by
  have hpath : IsPathConnected ({w : ℂ | 0 < w.re ∧ w ≠ 1}) := by
    refine ⟨2, by simp, fun w hw => ?_⟩
    have pos_comb : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → 0 < (1 - t) * 2 + t * w.re := by
      intro t ht0 ht1
      by_cases h0 : t = 0
      · subst h0; norm_num
      · nlinarith [hw.1, lt_of_le_of_ne ht0 (Ne.symm h0)]
    by_cases him : w.im = 0
    · have hre : w.re ≠ 1 := by
        intro h; apply hw.2; apply Complex.ext <;> simp [h, him]
      have seg : ∀ a b : ℂ, (∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • a + t • b ∈ {z : ℂ | 0 < z.re ∧ z ≠ 1}) →
          JoinedIn {z : ℂ | 0 < z.re ∧ z ≠ 1} a b := fun a b hab =>
        ⟨⟨⟨fun t => (1 - (t : ℝ)) • a + (t : ℝ) • b, by fun_prop⟩, by simp, by simp⟩,
          fun t => hab t t.2⟩
      have j1 : JoinedIn {z : ℂ | 0 < z.re ∧ z ≠ 1} 2 (2 + I) := seg 2 (2 + I) fun t ht => by
        refine ⟨by simp [Complex.real_smul]; linarith [ht.1, ht.2], fun h => ?_⟩
        have := congrArg Complex.re h; simp [Complex.real_smul] at this; linarith
      have j2 : JoinedIn {z : ℂ | 0 < z.re ∧ z ≠ 1} (2 + I) (w + I) := seg (2 + I) (w + I) fun t ht => by
        refine ⟨by simp [Complex.real_smul]; exact pos_comb ht.1 ht.2, fun h => ?_⟩
        have := congrArg Complex.im h; simp [Complex.real_smul, him] at this
      have j3 : JoinedIn {z : ℂ | 0 < z.re ∧ z ≠ 1} (w + I) w := seg (w + I) w fun t ht => by
        refine ⟨by simp [Complex.real_smul]; linarith [hw.1], fun h => ?_⟩
        have := congrArg Complex.re h; simp [Complex.real_smul] at this; exact hre (by linarith)
      exact (j1.trans j2).trans j3
    · refine ⟨⟨⟨fun t => (1 - (t : ℝ)) • (2 : ℂ) + (t : ℝ) • w, by fun_prop⟩, by simp, by simp⟩, fun t => ?_⟩
      refine ⟨by simp [Complex.real_smul]; exact pos_comb t.2.1 t.2.2, fun h => ?_⟩
      have hre := congrArg Complex.re h
      have him' := congrArg Complex.im h
      simp [Complex.real_smul] at hre him'
      rcases him' with ht0 | hwi
      · rw [ht0] at hre; norm_num at hre
      · exact him hwi
  exact hpath.isConnected.isPreconnected

private noncomputable def em4HzMain (α : ℝ) (s : ℂ) : ℂ :=
  (α : ℂ) ^ (-s) +
  ((1 : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1) +
  ((1 : ℂ) + (α : ℂ)) ^ (-s) / 2 +
  s * ((1 : ℂ) + (α : ℂ)) ^ (-s - 1) / 12 -
  s * (s + 1) * (s + 2) * ((1 : ℂ) + (α : ℂ)) ^ (-s - 3) / 720

private lemma hurwitzZeta_em4_of_one_lt_re {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    HurwitzZeta.hurwitzZeta (α : UnitAddCircle) s =
      em4HzMain α s - s * (s + 1) * (s + 2) * (s + 3) * em4Sum α s := by
  have hsne : s ≠ 1 := by intro h; rw [h] at hs; norm_num at hs
  have hhas := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := α) ⟨hα0.le, hα1⟩ hs
  have hhas' : HasSum (fun n : ℕ => ((n : ℂ) + (α : ℂ)) ^ (-s)) (HurwitzZeta.hurwitzZeta (α : UnitAddCircle) s) := by
    refine hhas.congr_fun fun n => ?_
    rw [one_div, Complex.cpow_neg]
  have htail_has : HasSum (fun m : ℕ => (((1 + m : ℕ) : ℂ) + (α : ℂ)) ^ (-s))
      (HurwitzZeta.hurwitzZeta (α : UnitAddCircle) s - (α : ℂ) ^ (-s)) := by
    have htail' := (hasSum_nat_add_iff' 1 (f := fun n : ℕ => ((n : ℂ) + (α : ℂ)) ^ (-s))).mpr hhas'
    simpa [Nat.cast_add, Nat.cast_one] using htail'.congr_fun fun m => by push_cast; ring_nf
  have hpart : ∀ M : ℕ,
      (∑ m ∈ Finset.range M, (((1 + m : ℕ) : ℂ) + (α : ℂ)) ^ (-s)) =
        (((1 : ℂ) + (α : ℂ)) ^ (1 - s) - ((1 : ℂ) + (M : ℂ) + (α : ℂ)) ^ (1 - s)) / (s - 1) +
        (((1 : ℂ) + (α : ℂ)) ^ (-s) - ((1 : ℂ) + (M : ℂ) + (α : ℂ)) ^ (-s)) / 2 +
        s * (((1 : ℂ) + (α : ℂ)) ^ (-s - 1) - ((1 : ℂ) + (M : ℂ) + (α : ℂ)) ^ (-s - 1)) / 12 -
        s * (s + 1) * (s + 2) *
          (((1 : ℂ) + (α : ℂ)) ^ (-s - 3) - ((1 : ℂ) + (M : ℂ) + (α : ℂ)) ^ (-s - 3)) / 720 -
        s * (s + 1) * (s + 2) * (s + 3) * ∑ m ∈ Finset.range M, em4Term α m s := by
    intro M
    induction M with
    | zero => simp
    | succ k ih =>
      have hc : 0 < (k : ℝ) + 1 + α := by positivity
      have hcast0 : (((k : ℝ) + 1 + α : ℝ) : ℂ) = (1 : ℂ) + (k : ℂ) + (α : ℂ) := by push_cast; ring
      have hcast1 : (((k : ℝ) + 1 + α + 1 : ℝ) : ℂ) = (1 : ℂ) + ((k + 1 : ℕ) : ℂ) + (α : ℂ) := by
        push_cast; ring
      have hst : ((1 : ℂ) + (k : ℂ) + (α : ℂ)) ^ (-s) =
          (((1 : ℂ) + (k : ℂ) + (α : ℂ)) ^ (1 - s) - ((1 : ℂ) + ((k + 1 : ℕ) : ℂ) + (α : ℂ)) ^ (1 - s)) / (s - 1) +
          (((1 : ℂ) + (k : ℂ) + (α : ℂ)) ^ (-s) - ((1 : ℂ) + ((k + 1 : ℕ) : ℂ) + (α : ℂ)) ^ (-s)) / 2 +
          s * (((1 : ℂ) + (k : ℂ) + (α : ℂ)) ^ (-s - 1) -
            ((1 : ℂ) + ((k + 1 : ℕ) : ℂ) + (α : ℂ)) ^ (-s - 1)) / 12 -
          s * (s + 1) * (s + 2) * (((1 : ℂ) + (k : ℂ) + (α : ℂ)) ^ (-s - 3) -
            ((1 : ℂ) + ((k + 1 : ℕ) : ℂ) + (α : ℂ)) ^ (-s - 3)) / 720 -
          s * (s + 1) * (s + 2) * (s + 3) * em4Term α k s := by
        simpa only [hcast0, hcast1, em4Term] using em4_unit_step hc hsne
      have hbase_k : ((1 + k : ℕ) : ℂ) + (α : ℂ) = (1 : ℂ) + (k : ℂ) + (α : ℂ) := by push_cast; ring
      have hlhs : ∑ m ∈ Finset.range (k + 1), (((1 + m : ℕ) : ℂ) + (α : ℂ)) ^ (-s) =
          (∑ m ∈ Finset.range k, (((1 + m : ℕ) : ℂ) + (α : ℂ)) ^ (-s)) +
            ((1 : ℂ) + (k : ℂ) + (α : ℂ)) ^ (-s) := by rw [Finset.sum_range_succ, hbase_k]
      rw [hlhs, congrArg₂ (· + ·) ih hst, Finset.sum_range_succ (f := fun m => em4Term α m s)]
      ring
  have ht_cpow : ∀ {z : ℂ}, z.re < 0 →
      Tendsto (fun M : ℕ => ((1 : ℂ) + (M : ℂ) + (α : ℂ)) ^ z) atTop (𝓝 0) := by
    intro z hz
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ M : ℕ, ‖((1 : ℂ) + (M : ℂ) + (α : ℂ)) ^ z‖ = (1 + (M : ℝ) + α) ^ z.re := fun M => by
      have hpos : 0 < 1 + (M : ℝ) + α := by positivity
      rw [show (1 : ℂ) + (M : ℂ) + (α : ℂ) = (((1 + (M : ℝ) + α : ℝ) : ℂ)) by push_cast; rfl]
      exact Complex.norm_cpow_eq_rpow_re_of_pos hpos z
    simp_rw [hnorm]
    have hpos_neg : 0 < -z.re := by linarith
    have hgrow : Tendsto (fun M : ℕ => 1 + (M : ℝ) + α) atTop atTop := by
      have : Tendsto (fun M : ℕ => (M : ℝ) + (1 + α)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact this.congr fun M => by ring
    simpa [Function.comp_def, neg_neg] using (tendsto_rpow_neg_atTop hpos_neg).comp hgrow
  have ht1 := ht_cpow (z := 1 - s) (by simp; linarith)
  have ht2 := ht_cpow (z := -s) (by simp; linarith)
  have ht3 := ht_cpow (z := -s - 1) (by simp; linarith)
  have ht4 := ht_cpow (z := -s - 3) (by simp; linarith)
  have ht_em : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, em4Term α m s) atTop (𝓝 (em4Sum α s)) :=
    (em4Sum_summable hα0 (by linarith : 0 < s.re)).hasSum.tendsto_sum_nat
  have ht_rhs : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, (((1 + m : ℕ) : ℂ) + (α : ℂ)) ^ (-s)) atTop
      (𝓝 (((1 : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1) +
        ((1 : ℂ) + (α : ℂ)) ^ (-s) / 2 +
        s * ((1 : ℂ) + (α : ℂ)) ^ (-s - 1) / 12 -
        s * (s + 1) * (s + 2) * ((1 : ℂ) + (α : ℂ)) ^ (-s - 3) / 720 -
        s * (s + 1) * (s + 2) * (s + 3) * em4Sum α s)) := by
    simp_rw [hpart]
    have c1 := (tendsto_const_nhds (x := ((1 : ℂ) + (α : ℂ)) ^ (1 - s)).sub ht1).div_const (s - 1)
    have c2 := (tendsto_const_nhds (x := ((1 : ℂ) + (α : ℂ)) ^ (-s)).sub ht2).div_const (2 : ℂ)
    have c3 := ((tendsto_const_nhds (x := ((1 : ℂ) + (α : ℂ)) ^ (-s - 1)).sub ht3).const_mul s).div_const (12 : ℂ)
    have c4 := ((tendsto_const_nhds (x := ((1 : ℂ) + (α : ℂ)) ^ (-s - 3)).sub ht4).const_mul
      (s * (s + 1) * (s + 2))).div_const (720 : ℂ)
    have c5 := ht_em.const_mul (s * (s + 1) * (s + 2) * (s + 3))
    simpa using (((c1.add c2).add c3).sub c4).sub c5
  have heq := tendsto_nhds_unique htail_has.tendsto_sum_nat ht_rhs
  have : HurwitzZeta.hurwitzZeta (α : UnitAddCircle) s =
      (α : ℂ) ^ (-s) + (HurwitzZeta.hurwitzZeta (α : UnitAddCircle) s - (α : ℂ) ^ (-s)) := by ring
  rw [this, heq]; unfold em4HzMain; ring

private lemma hurwitzZeta_em4_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    HurwitzZeta.hurwitzZeta (α : UnitAddCircle) s =
      em4HzMain α s - s * (s + 1) * (s + 2) * (s + 3) * em4Sum α s := by
  let U : Set ℂ := {w : ℂ | 0 < w.re ∧ w ≠ 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
  let f : ℂ → ℂ := fun w => HurwitzZeta.hurwitzZeta (α : UnitAddCircle) w
  let g : ℂ → ℂ := fun w => em4HzMain α w - w * (w + 1) * (w + 2) * (w + 3) * em4Sum α w
  have ha_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
  have h1a_ne : ((1 : ℂ) + (α : ℂ)) ≠ 0 := by
    have hp : 0 < 1 + α := by positivity
    rw [show (1 : ℂ) + (α : ℂ) = (((1 + α : ℝ) : ℂ)) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr hp.ne'
  have hf : AnalyticOnNhd ℂ f U := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hU_open
    exact (HurwitzZeta.differentiableAt_hurwitzZeta _ hw.2).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ g U := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hU_open
    have d0 : DifferentiableAt ℂ (fun z => (α : ℂ) ^ (-z)) w :=
      (differentiableAt_id.neg).const_cpow (Or.inl ha_ne)
    have d1 : DifferentiableAt ℂ (fun z => ((1 : ℂ) + (α : ℂ)) ^ (1 - z) / (z - 1)) w :=
      ((differentiableAt_id.const_sub 1).const_cpow (Or.inl h1a_ne)).div
        (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hw.2)
    have d2 : DifferentiableAt ℂ (fun z => ((1 : ℂ) + (α : ℂ)) ^ (-z) / 2) w :=
      ((differentiableAt_id.neg).const_cpow (Or.inl h1a_ne)).div_const 2
    have d3 : DifferentiableAt ℂ (fun z => z * ((1 : ℂ) + (α : ℂ)) ^ (-z - 1) / 12) w :=
      (differentiableAt_id.mul ((differentiableAt_id.neg.sub_const 1).const_cpow
        (Or.inl h1a_ne))).div_const 12
    have d4 : DifferentiableAt ℂ (fun z => z * (z + 1) * (z + 2) * ((1 : ℂ) + (α : ℂ)) ^ (-z - 3) / 720) w :=
      (((differentiableAt_id.mul (differentiableAt_id.add_const 1)).mul
        (differentiableAt_id.add_const 2)).mul
        ((differentiableAt_id.neg.sub_const 3).const_cpow (Or.inl h1a_ne))).div_const 720
    have d5 : DifferentiableAt ℂ (fun z => z * (z + 1) * (z + 2) * (z + 3) * em4Sum α z) w :=
      (((differentiableAt_id.mul (differentiableAt_id.add_const 1)).mul
        (differentiableAt_id.add_const 2)).mul (differentiableAt_id.add_const 3)).mul
        (em4Sum_differentiableAt hα0 hw.1)
    have dmain : DifferentiableAt ℂ (em4HzMain α) w := (((d0.add d1).add d2).add d3).sub d4
    exact (dmain.sub d5).differentiableWithinAt
  have hev : f =ᶠ[𝓝 (2 : ℂ)] g := by
    refine eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp : (1 : ℝ) < (2 : ℂ).re)) fun w hw => ?_
    exact hurwitzZeta_em4_of_one_lt_re hα0 hα1 hw
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_rightHalf_compl_one
    (⟨by simp, by norm_num⟩ : (2 : ℂ) ∈ U) hev ⟨hs, h1⟩

private lemma zmod_Icc_sum {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (∑ j : ZMod q, f j) = ∑ a ∈ Finset.Icc 1 q, f (a : ZMod q) := by
  have hq : 0 < q := NeZero.pos q
  symm
  refine Finset.sum_nbij (fun a => (a : ZMod q)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    have hmod : a % q = b % q := (ZMod.natCast_eq_natCast_iff' a b q).mp hab
    by_cases haq : a = q
    · by_cases hbq : b = q
      · exact haq.trans hbq.symm
      · exfalso
        have hblt : b < q := lt_of_le_of_ne hb.2 hbq
        rw [haq, Nat.mod_self, Nat.mod_eq_of_lt hblt] at hmod; omega
    · by_cases hbq : b = q
      · exfalso
        have halt : a < q := lt_of_le_of_ne ha.2 haq
        rw [hbq, Nat.mod_self, Nat.mod_eq_of_lt halt] at hmod; omega
      · have halt : a < q := lt_of_le_of_ne ha.2 haq
        have hblt : b < q := lt_of_le_of_ne hb.2 hbq
        rwa [Nat.mod_eq_of_lt halt, Nat.mod_eq_of_lt hblt] at hmod
  · intro j _
    by_cases hj : j.val = 0
    · refine ⟨q, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hq, le_rfl⟩), ?_⟩
      have hj0 : j = 0 := by
        have := ZMod.natCast_zmod_val j; rw [hj, Nat.cast_zero] at this; exact this.symm
      simp [hj0]
    · refine ⟨j.val, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hj, (ZMod.val_lt j).le⟩), ?_⟩
      exact ZMod.natCast_zmod_val j

private lemma toAddCircle_of_Icc {q a : ℕ} [NeZero q] (ha : a ∈ Finset.Icc 1 q) :
    ZMod.toAddCircle (a : ZMod q) = (((a : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) := by
  rw [Finset.mem_Icc] at ha; rw [ZMod.toAddCircle_apply]
  by_cases haq : a = q
  · subst haq
    have hq0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne a)
    rw [ZMod.natCast_self, ZMod.val_zero, Nat.cast_zero, zero_div, div_self hq0]
    exact (AddCircle.coe_period (1 : ℝ)).symm.trans (by simp)
  · have halt : a < q := lt_of_le_of_ne ha.2 haq
    rw [ZMod.val_natCast_of_lt halt]

private lemma cpow_ofReal_mul_shift {q x : ℝ} (hq : 0 < q) (hx : 0 < x) (s k : ℂ) :
    (q : ℂ) ^ (-s) * ((x / q : ℝ) : ℂ) ^ (k - s) = (x : ℂ) ^ (k - s) / (q : ℂ) ^ k := by
  have h1 : ((x / q : ℝ) : ℂ) ^ (k - s) = ((x : ℝ) : ℂ) ^ (k - s) * ((q⁻¹ : ℝ) : ℂ) ^ (k - s) := by
    rw [← Complex.mul_cpow_ofReal_nonneg hx.le (inv_nonneg.mpr hq.le)]
    congr 1; push_cast; ring
  have h2 : ((q⁻¹ : ℝ) : ℂ) ^ (k - s) = (q : ℂ) ^ (-(k - s)) := by
    rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite,
      if_neg (by rw [Complex.arg_eq_pi_iff]; rintro ⟨h, _⟩; simp at h; linarith),
      Complex.cpow_neg]
  rw [h1, h2]
  have hadd : (q : ℂ) ^ (-s) * (q : ℂ) ^ (-(k - s)) = (q : ℂ) ^ (-k) := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hq.ne')]
    congr 1; ring
  calc (q : ℂ) ^ (-s) * ((x : ℂ) ^ (k - s) * (q : ℂ) ^ (-(k - s)))
      = (x : ℂ) ^ (k - s) * ((q : ℂ) ^ (-s) * (q : ℂ) ^ (-(k - s))) := by ring
    _ = (x : ℂ) ^ (k - s) / (q : ℂ) ^ k := by rw [hadd, Complex.cpow_neg, div_eq_mul_inv]

private noncomputable def em4Aq (q x : ℝ) (s : ℂ) : ℂ :=
  (x : ℂ) / ((q : ℂ) * (s - 1)) + 1 / 2 + (q : ℂ) * s / (12 * (x : ℂ)) -
    (q : ℂ) ^ 3 * s * (s + 1) * (s + 2) / (720 * (x : ℂ) ^ 3)

private lemma q_mul_em4HzMain {q x : ℝ} (hq : 0 < q) (hx : 0 < x) (s : ℂ) :
    (q : ℂ) ^ (-s) * em4HzMain (x / q) s =
      (x : ℂ) ^ (-s) + em4Aq q (q + x) s * ((q + x : ℝ) : ℂ) ^ (-s) := by
  have hqx : 0 < q + x := by linarith
  have hqx_ne : ((q + x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hqx.ne'
  have hc0 : (q : ℂ) ^ (-s) * ((x / q : ℝ) : ℂ) ^ (-s) = (x : ℂ) ^ (-s) := by
    simpa using cpow_ofReal_mul_shift hq hx s 0
  have hc1a : (1 : ℂ) + ((x / q : ℝ) : ℂ) = (((q + x) / q : ℝ) : ℂ) := by
    push_cast; field_simp [hq.ne']
  have hc1 : (q : ℂ) ^ (-s) * (((q + x) / q : ℝ) : ℂ) ^ (1 - s) =
      ((q + x : ℝ) : ℂ) ^ (1 - s) / (q : ℂ) := by
    simpa using cpow_ofReal_mul_shift hq hqx s 1
  have hc2 : (q : ℂ) ^ (-s) * (((q + x) / q : ℝ) : ℂ) ^ (-s) = ((q + x : ℝ) : ℂ) ^ (-s) := by
    simpa using cpow_ofReal_mul_shift hq hqx s 0
  have hc3 : (q : ℂ) ^ (-s) * (((q + x) / q : ℝ) : ℂ) ^ (-s - 1) =
      (q : ℂ) * ((q + x : ℝ) : ℂ) ^ (-s - 1) := by
    have := cpow_ofReal_mul_shift hq hqx s (-1)
    rw [show (-1 : ℂ) - s = -s - 1 by ring, Complex.cpow_neg_one, div_inv_eq_mul] at this
    exact this.trans (mul_comm _ _)
  have hc4 : (q : ℂ) ^ (-s) * (((q + x) / q : ℝ) : ℂ) ^ (-s - 3) =
      (q : ℂ) ^ 3 * ((q + x : ℝ) : ℂ) ^ (-s - 3) := by
    have := cpow_ofReal_mul_shift hq hqx s (-3)
    rw [show (-3 : ℂ) - s = -s - 3 by ring] at this
    rw [this]
    have hq3 : (q : ℂ) ^ (-3 : ℂ) = ((q : ℂ) ^ 3)⁻¹ := by
      rw [Complex.cpow_neg]; norm_cast
    rw [hq3, div_inv_eq_mul, mul_comm]
  have hp1 : ((q + x : ℝ) : ℂ) ^ (1 - s) = ((q + x : ℝ) : ℂ) * ((q + x : ℝ) : ℂ) ^ (-s) := by
    rw [show (1 - s : ℂ) = 1 + (-s) by ring, Complex.cpow_add 1 (-s) hqx_ne, Complex.cpow_one]
  have hpm1 : ((q + x : ℝ) : ℂ) ^ (-s - 1) = ((q + x : ℝ) : ℂ)⁻¹ * ((q + x : ℝ) : ℂ) ^ (-s) := by
    rw [show (-s - 1 : ℂ) = (-1 : ℂ) + (-s) by ring, Complex.cpow_add (-1) (-s) hqx_ne,
      Complex.cpow_neg_one]
  have hpm3 : ((q + x : ℝ) : ℂ) ^ (-s - 3) = (((q + x : ℝ) : ℂ)⁻¹ ^ 3) * ((q + x : ℝ) : ℂ) ^ (-s) := by
    rw [show (-s - 3 : ℂ) = (-3 : ℂ) + (-s) by ring, Complex.cpow_add (-3) (-s) hqx_ne,
      Complex.cpow_neg]
    norm_cast; rw [inv_pow]
  unfold em4HzMain
  rw [mul_sub, mul_add, mul_add, mul_add, hc1a, hc0]
  rw [show (q : ℂ) ^ (-s) * ((((q + x) / q : ℝ) : ℂ) ^ (1 - s) / (s - 1)) =
      ((q : ℂ) ^ (-s) * (((q + x) / q : ℝ) : ℂ) ^ (1 - s)) / (s - 1) by ring, hc1,
    show (q : ℂ) ^ (-s) * ((((q + x) / q : ℝ) : ℂ) ^ (-s) / 2) =
      ((q : ℂ) ^ (-s) * (((q + x) / q : ℝ) : ℂ) ^ (-s)) / 2 by ring, hc2,
    show (q : ℂ) ^ (-s) * (s * (((q + x) / q : ℝ) : ℂ) ^ (-s - 1) / 12) =
      s * ((q : ℂ) ^ (-s) * (((q + x) / q : ℝ) : ℂ) ^ (-s - 1)) / 12 by ring, hc3,
    show (q : ℂ) ^ (-s) * (s * (s + 1) * (s + 2) * (((q + x) / q : ℝ) : ℂ) ^ (-s - 3) / 720) =
      s * (s + 1) * (s + 2) * ((q : ℂ) ^ (-s) * (((q + x) / q : ℝ) : ℂ) ^ (-s - 3)) / 720 by ring, hc4]
  rw [hp1, hpm1, hpm3]
  unfold em4Aq
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring


private lemma exp_bound_n6 {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120)| ≤
      |x| ^ 6 * (7 / 4320) := by
  have h := Real.exp_bound hx (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h ⊢; linarith [h]

private lemma log_bounds_of_exp8 {a lo hi : ℝ} (ha : 0 < a)
    (hlo : Real.exp (lo / 8) ^ 8 < a) (hhi : a < Real.exp (hi / 8) ^ 8) :
    lo < Real.log a ∧ Real.log a < hi := by
  have e8 : ∀ t : ℝ, Real.exp (t / 8) ^ 8 = Real.exp t := fun t => by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [e8] at hlo hhi
  exact ⟨(Real.lt_log_iff_exp_lt ha).mpr hlo, (Real.log_lt_iff_lt_exp ha).mpr hhi⟩

private lemma log2_bounds : (693147 / 1000000 : ℝ) < Real.log 2 ∧ Real.log 2 < 693148 / 1000000 :=
  ⟨Real.log_two_gt_d9.trans' (by norm_num), Real.log_two_lt_d9.trans (by norm_num)⟩

private lemma log3_bounds : (1098611 / 1000000 : ℝ) < Real.log 3 ∧ Real.log 3 < 1098614 / 1000000 := by
  apply log_bounds_of_exp8 (by norm_num)
  · have h := exp_bound_n6 (x := (1098611 / 1000000 : ℝ) / 8) (by norm_num)
    have h1 : Real.exp ((1098611 / 1000000 : ℝ) / 8) < 5736013 / 5000000 := by
      have := (abs_le.mp h).2; norm_num at this; linarith
    have h0 : 0 ≤ Real.exp ((1098611 / 1000000 : ℝ) / 8) := (Real.exp_pos _).le
    calc Real.exp ((1098611 / 1000000 : ℝ) / 8) ^ 8 < (5736013 / 5000000 : ℝ) ^ 8 := by gcongr
      _ < 3 := by norm_num
  · have h := exp_bound_n6 (x := (1098614 / 1000000 : ℝ) / 8) (by norm_num)
    have h1 : (11472029 / 10000000 : ℝ) < Real.exp ((1098614 / 1000000 : ℝ) / 8) := by
      have := (abs_le.mp h).1; norm_num at this; linarith
    calc (3 : ℝ) < (11472029 / 10000000 : ℝ) ^ 8 := by norm_num
      _ < Real.exp ((1098614 / 1000000 : ℝ) / 8) ^ 8 := by gcongr

private lemma log4_bounds : (1386294 / 1000000 : ℝ) < Real.log 4 ∧ Real.log 4 < 1386296 / 1000000 := by
  have h : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  rw [h]; constructor <;> linarith [log2_bounds.1, log2_bounds.2]

private lemma log5_bounds : (1609435 / 1000000 : ℝ) < Real.log 5 ∧ Real.log 5 < 1609441 / 1000000 := by
  apply log_bounds_of_exp8 (by norm_num)
  · have h := exp_bound_n6 (x := (1609435 / 1000000 : ℝ) / 8) (by norm_num)
    have h1 : Real.exp ((1609435 / 1000000 : ℝ) / 8) < 6114221 / 5000000 := by
      have := (abs_le.mp h).2; norm_num at this; linarith
    have h0 : 0 ≤ Real.exp ((1609435 / 1000000 : ℝ) / 8) := (Real.exp_pos _).le
    calc Real.exp ((1609435 / 1000000 : ℝ) / 8) ^ 8 < (6114221 / 5000000 : ℝ) ^ 8 := by gcongr
      _ < 5 := by norm_num
  · have h := exp_bound_n6 (x := (1609441 / 1000000 : ℝ) / 8) (by norm_num)
    have h1 : (382139 / 312500 : ℝ) < Real.exp ((1609441 / 1000000 : ℝ) / 8) := by
      have := (abs_le.mp h).1; norm_num at this; linarith
    calc (5 : ℝ) < (382139 / 312500 : ℝ) ^ 8 := by norm_num
      _ < Real.exp ((1609441 / 1000000 : ℝ) / 8) ^ 8 := by gcongr

private lemma log6_bounds : (1791758 / 1000000 : ℝ) < Real.log 6 ∧ Real.log 6 < 1791762 / 1000000 := by
  have h : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [h]; constructor <;> linarith [log2_bounds.1, log2_bounds.2, log3_bounds.1, log3_bounds.2]

private lemma log7_bounds : (1945907 / 1000000 : ℝ) < Real.log 7 ∧ Real.log 7 < 1945916 / 1000000 := by
  apply log_bounds_of_exp8 (by norm_num)
  · have h := exp_bound_n6 (x := (1945907 / 1000000 : ℝ) / 8) (by norm_num)
    have h1 : Real.exp ((1945907 / 1000000 : ℝ) / 8) < 12753727 / 10000000 := by
      have := (abs_le.mp h).2; norm_num at this; linarith
    have h0 : 0 ≤ Real.exp ((1945907 / 1000000 : ℝ) / 8) := (Real.exp_pos _).le
    calc Real.exp ((1945907 / 1000000 : ℝ) / 8) ^ 8 < (12753727 / 10000000 : ℝ) ^ 8 := by gcongr
      _ < 7 := by norm_num
  · have h := exp_bound_n6 (x := (1945916 / 1000000 : ℝ) / 8) (by norm_num)
    have h1 : (6376867 / 5000000 : ℝ) < Real.exp ((1945916 / 1000000 : ℝ) / 8) := by
      have := (abs_le.mp h).1; norm_num at this; linarith
    calc (7 : ℝ) < (6376867 / 5000000 : ℝ) ^ 8 := by norm_num
      _ < Real.exp ((1945916 / 1000000 : ℝ) / 8) ^ 8 := by gcongr

private lemma log8_bounds : (2079441 / 1000000 : ℝ) < Real.log 8 ∧ Real.log 8 < 2079444 / 1000000 := by
  have h : Real.log 8 = 3 * Real.log 2 := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; ring
  rw [h]; constructor <;> linarith [log2_bounds.1, log2_bounds.2]

private lemma log9_bounds : (2197222 / 1000000 : ℝ) < Real.log 9 ∧ Real.log 9 < 2197228 / 1000000 := by
  have h : Real.log 9 = 2 * Real.log 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; ring
  rw [h]; constructor <;> linarith [log3_bounds.1, log3_bounds.2]

private lemma inv_sqrt_bounds_of_sq {n a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h1 : a ^ 2 * n ≤ 1) (h2 : 1 ≤ b ^ 2 * n) (hn : 0 < n) :
    a ≤ (Real.sqrt n)⁻¹ ∧ (Real.sqrt n)⁻¹ ≤ b := by
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hsq1 : Real.sqrt n ≤ a⁻¹ := by
    rw [Real.sqrt_le_iff]; refine ⟨(inv_pos.mpr ha).le, ?_⟩
    rw [inv_pow, ← one_div]
    exact (le_div_iff₀ (sq_pos_of_pos ha)).mpr (by linarith)
  have hsq2 : b⁻¹ ≤ Real.sqrt n := by
    rw [Real.le_sqrt (inv_pos.mpr hb).le hn.le, inv_pow, ← one_div]
    exact (div_le_iff₀ (sq_pos_of_pos hb)).mpr (by linarith)
  exact ⟨(le_inv_comm₀ hs0 ha).mp hsq1, (inv_le_comm₀ hb hs0).mp hsq2⟩

private lemma inv_sqrt2_bounds : (707106 / 1000000 : ℝ) ≤ (Real.sqrt 2)⁻¹ ∧ (Real.sqrt 2)⁻¹ ≤ 707107 / 1000000 :=
  inv_sqrt_bounds_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt3_bounds : (577350 / 1000000 : ℝ) ≤ (Real.sqrt 3)⁻¹ ∧ (Real.sqrt 3)⁻¹ ≤ 577351 / 1000000 :=
  inv_sqrt_bounds_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt4_eq : (Real.sqrt 4)⁻¹ = (1 / 2 : ℝ) := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

private lemma inv_sqrt5_bounds : (447213 / 1000000 : ℝ) ≤ (Real.sqrt 5)⁻¹ ∧ (Real.sqrt 5)⁻¹ ≤ 447214 / 1000000 :=
  inv_sqrt_bounds_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt6_bounds : (408248 / 1000000 : ℝ) ≤ (Real.sqrt 6)⁻¹ ∧ (Real.sqrt 6)⁻¹ ≤ 408249 / 1000000 :=
  inv_sqrt_bounds_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt7_bounds : (377964 / 1000000 : ℝ) ≤ (Real.sqrt 7)⁻¹ ∧ (Real.sqrt 7)⁻¹ ≤ 377965 / 1000000 :=
  inv_sqrt_bounds_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt8_bounds : (353553 / 1000000 : ℝ) ≤ (Real.sqrt 8)⁻¹ ∧ (Real.sqrt 8)⁻¹ ≤ 353554 / 1000000 :=
  inv_sqrt_bounds_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt9_eq : (Real.sqrt 9)⁻¹ = (1 / 3 : ℝ) := by
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

private lemma cpow_half_it_eq {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (x : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) =
      ((Real.sqrt x)⁻¹ : ℂ) * Complex.exp (-((t * Real.log x : ℝ) : ℂ) * I) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log hx.le]
  have hexp : (Real.log x : ℂ) * -(1 / 2 + (t : ℂ) * I) =
      ((-(Real.log x / 2) : ℝ) : ℂ) + -((t * Real.log x : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [hexp, Complex.exp_add, ← Complex.ofReal_exp]
  congr 1
  have hsq : Real.sqrt x = Real.exp (Real.log x / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, mul_one_div]
  rw [hsq, Real.exp_neg, ← Complex.ofReal_inv]

private lemma norm_exp_I_eq_one (t : ℝ) : ‖Complex.exp ((t : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_exp]; simp

private lemma norm_exp_neg_I_eq_one (t : ℝ) : ‖Complex.exp ((-(t : ℝ) : ℂ) * I)‖ = 1 := by
  simpa using norm_exp_I_eq_one (-t)

private lemma norm_exp_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I)‖ ≤ |a - b| := by
  have h1 : ‖Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I)‖ =
      ‖Complex.exp (((a - b : ℝ) : ℂ) * I) - 1‖ := by
    have heq : Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I) =
        Complex.exp ((b : ℂ) * I) * (Complex.exp (((a - b : ℝ) : ℂ) * I) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [heq, norm_mul, norm_exp_I_eq_one, one_mul]
  rw [h1]
  have hre : (Complex.exp (((a - b : ℝ) : ℂ) * I) - 1).re = Real.cos (a - b) - 1 := by simp [Complex.exp_re]
  have him : (Complex.exp (((a - b : ℝ) : ℂ) * I) - 1).im = Real.sin (a - b) := by simp [Complex.exp_im]
  have hsq : ‖Complex.exp (((a - b : ℝ) : ℂ) * I) - 1‖ ^ 2 ≤ (a - b) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := a - b), Real.cos_sq_add_sin_sq (a - b)]
  nlinarith [norm_nonneg (Complex.exp (((a - b : ℝ) : ℂ) * I) - 1), sq_abs (a - b), abs_nonneg (a - b)]

private lemma norm_complex_le_re_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  have hsq : ‖z‖ ^ 2 ≤ (|z.re| + |z.im|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [sq_abs z.re, sq_abs z.im, abs_nonneg z.re, abs_nonneg z.im]
  nlinarith [norm_nonneg z, abs_nonneg z.re, abs_nonneg z.im]

private lemma norm_le_one_of_sq {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 1) :
    ‖(a : ℂ) + (b : ℂ) * I‖ ≤ 1 := by
  have hsq : ‖(a : ℂ) + (b : ℂ) * I‖ ^ 2 ≤ 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simpa [sq] using h
  nlinarith [norm_nonneg ((a : ℂ) + (b : ℂ) * I)]

private lemma norm_le_of_sq {z : ℂ} {B : ℝ} (_hB : 0 ≤ B) (h : z.re ^ 2 + z.im ^ 2 ≤ B ^ 2) :
    ‖z‖ ≤ B := by
  have hsq : ‖z‖ ^ 2 ≤ B ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]; exact h
  nlinarith [norm_nonneg z]

private lemma norm_ge_of_sq {z : ℂ} {B : ℝ} (_hB : 0 ≤ B) (h : B ^ 2 ≤ z.re ^ 2 + z.im ^ 2) :
    B ≤ ‖z‖ := by
  have hsq : B ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]; exact h
  nlinarith [norm_nonneg z]

private lemma cpow2_step {z w w' : ℂ} {ε δ : ℝ}
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (h1 : ‖z - w‖ ≤ ε) (h2 : ‖w ^ 2 - w'‖ ≤ δ) :
    ‖z ^ 2 - w'‖ ≤ 2 * ε + δ := by
  have hsq : ‖z ^ 2 - w ^ 2‖ ≤ 2 * ε := by
    have : z ^ 2 - w ^ 2 = (z - w) * (z + w) := by ring
    rw [this, norm_mul]
    nlinarith [norm_add_le z w, norm_nonneg (z - w), norm_nonneg (z + w)]
  calc ‖z ^ 2 - w'‖ = ‖(z ^ 2 - w ^ 2) + (w ^ 2 - w')‖ := by ring_nf
    _ ≤ ‖z ^ 2 - w ^ 2‖ + ‖w ^ 2 - w'‖ := norm_add_le _ _
    _ ≤ 2 * ε + δ := by linarith

private lemma cis_small_approx {t q c0 s0 ε : ℝ} (hq : |q| ≤ 1)
    (h : |t - q| + |q| ^ 4 * (5 / 96) + |q| ^ 5 / 100 +
      |(1 - q ^ 2 / 2) - c0| + |-(q - q ^ 3 / 6) - s0| ≤ ε) :
    ‖Complex.exp ((-(t : ℝ) : ℂ) * I) - ((c0 : ℂ) + (s0 : ℂ) * I)‖ ≤ ε := by
  have h1 : ‖Complex.exp ((-(t : ℝ) : ℂ) * I) - Complex.exp ((-(q : ℝ) : ℂ) * I)‖ ≤ |t - q| := by
    have h0 := norm_exp_I_sub_le (-t) (-q)
    rw [show |-t - -q| = |t - q| by rw [show -t - -q = -(t - q) by ring, abs_neg]] at h0
    simpa using h0
  have h2 : ‖Complex.exp ((-(q : ℝ) : ℂ) * I) - ((c0 : ℂ) + (s0 : ℂ) * I)‖ ≤
      |Real.cos q - c0| + |-Real.sin q - s0| := by
    have hle := norm_complex_le_re_im (Complex.exp ((-(q : ℝ) : ℂ) * I) - ((c0 : ℂ) + (s0 : ℂ) * I))
    simpa [Complex.exp_re, Complex.exp_im, Real.cos_neg, Real.sin_neg] using hle
  have hc := Real.cos_bound hq; have hs := Real.sin_bound hq
  have h3 : |Real.cos q - c0| ≤ |q| ^ 4 * (5 / 96) + |(1 - q ^ 2 / 2) - c0| := by
    calc |Real.cos q - c0| = |(Real.cos q - (1 - q ^ 2 / 2)) + ((1 - q ^ 2 / 2) - c0)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have h4 : |-Real.sin q - s0| ≤ |q| ^ 5 / 100 + |-(q - q ^ 3 / 6) - s0| := by
    calc |-Real.sin q - s0| = |-(Real.sin q - (q - q ^ 3 / 6)) + (-(q - q ^ 3 / 6) - s0)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ = _ := by rw [abs_neg]
      _ ≤ _ := by linarith
  calc ‖Complex.exp ((-(t : ℝ) : ℂ) * I) - ((c0 : ℂ) + (s0 : ℂ) * I)‖
      = ‖(Complex.exp ((-(t : ℝ) : ℂ) * I) - Complex.exp ((-(q : ℝ) : ℂ) * I)) +
          (Complex.exp ((-(q : ℝ) : ℂ) * I) - ((c0 : ℂ) + (s0 : ℂ) * I))‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ ≤ ε := by linarith

private lemma cis_16_approx {θ q c0 s0 c1 s1 c2 s2 c3 s3 c4 s4 ε0 ε : ℝ}
    (hq : |q| ≤ 1)
    (h0 : |θ / 16 - q| + |q| ^ 4 * (5 / 96) + |q| ^ 5 / 100 +
      |(1 - q ^ 2 / 2) - c0| + |-(q - q ^ 3 / 6) - s0| ≤ ε0)
    (hsq0 : c0 ^ 2 + s0 ^ 2 ≤ 1) (hsq1 : c1 ^ 2 + s1 ^ 2 ≤ 1)
    (hsq2 : c2 ^ 2 + s2 ^ 2 ≤ 1) (hsq3 : c3 ^ 2 + s3 ^ 2 ≤ 1)
    (hstep : 16 * ε0 +
      8 * (|(c0 ^ 2 - s0 ^ 2) - c1| + |2 * c0 * s0 - s1|) +
      4 * (|(c1 ^ 2 - s1 ^ 2) - c2| + |2 * c1 * s1 - s2|) +
      2 * (|(c2 ^ 2 - s2 ^ 2) - c3| + |2 * c2 * s2 - s3|) +
      (|(c3 ^ 2 - s3 ^ 2) - c4| + |2 * c3 * s3 - s4|) ≤ ε) :
    ‖Complex.exp ((-(θ : ℝ) : ℂ) * I) - ((c4 : ℂ) + (s4 : ℂ) * I)‖ ≤ ε := by
  have heq : ∀ u : ℝ, Complex.exp ((-(u : ℝ) : ℂ) * I) ^ 2 = Complex.exp ((-((2 * u : ℝ)) : ℂ) * I) := fun u => by
    rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
  have hsqerr : ∀ a b a' b' : ℝ,
      ‖((a : ℂ) + (b : ℂ) * I) ^ 2 - ((a' : ℂ) + (b' : ℂ) * I)‖ ≤ |(a ^ 2 - b ^ 2) - a'| + |2 * a * b - b'| := by
    intro a b a' b'
    have hle := norm_complex_le_re_im (((a : ℂ) + (b : ℂ) * I) ^ 2 - ((a' : ℂ) + (b' : ℂ) * I))
    have hre : (((a : ℂ) + (b : ℂ) * I) ^ 2 - ((a' : ℂ) + (b' : ℂ) * I)).re = (a ^ 2 - b ^ 2) - a' := by simp [sq]
    have him : (((a : ℂ) + (b : ℂ) * I) ^ 2 - ((a' : ℂ) + (b' : ℂ) * I)).im = 2 * a * b - b' := by
      simp [sq]; ring
    rwa [hre, him] at hle
  have hz : ∀ u : ℝ, ‖Complex.exp ((-(u : ℝ) : ℂ) * I)‖ ≤ 1 := fun u => by
    simpa using (norm_exp_I_eq_one (-u)).le
  have h1 := cis_small_approx hq h0
  have h2 := cpow2_step (hz (θ / 16)) (norm_le_one_of_sq hsq0) h1 (hsqerr c0 s0 c1 s1)
  rw [heq] at h2
  have h3 := cpow2_step (hz (2 * (θ / 16))) (norm_le_one_of_sq hsq1) h2 (hsqerr c1 s1 c2 s2)
  rw [heq] at h3
  have h4 := cpow2_step (hz (2 * (2 * (θ / 16)))) (norm_le_one_of_sq hsq2) h3 (hsqerr c2 s2 c3 s3)
  rw [heq] at h4
  have h5 := cpow2_step (hz (2 * (2 * (2 * (θ / 16))))) (norm_le_one_of_sq hsq3) h4 (hsqerr c3 s3 c4 s4)
  rw [heq] at h5
  have h16 : 2 * (2 * (2 * (2 * (θ / 16)))) = θ := by ring
  rw [h16] at h5
  linarith

private lemma cis_step_mul {u u' v v' z' : ℂ} {εu εv δ εtot : ℝ}
    (hu : ‖u - u'‖ ≤ εu) (hv : ‖v - v'‖ ≤ εv)
    (hvn : ‖v‖ ≤ 1) (hu'n : ‖u'‖ ≤ 1)
    (heps : εu + εv + δ ≤ εtot)
    (hprod : ‖u' * v' - z'‖ ≤ δ) :
    ‖u * v - z'‖ ≤ εtot := by
  have hid : u * v - z' = (u - u') * v + u' * (v - v') + (u' * v' - z') := by ring
  rw [hid]
  have t1 := norm_add_le ((u - u') * v + u' * (v - v')) (u' * v' - z')
  have t2 := norm_add_le ((u - u') * v) (u' * (v - v'))
  have m1 : ‖(u - u') * v‖ ≤ εu * 1 := by
    rw [norm_mul]; exact mul_le_mul hu hvn (norm_nonneg _) (le_trans (norm_nonneg _) hu)
  have m2 : ‖u' * (v - v')‖ ≤ 1 * εv := by
    rw [norm_mul]; exact mul_le_mul hu'n hv (norm_nonneg _) zero_le_one
  linarith



private lemma prim_mod3 (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive) :
    χ 0 = 0 ∧ χ 1 = 1 ∧ χ 2 = -1 := by
  have h0nu : ¬ IsUnit (0 : ZMod 3) := fun ⟨u, hu⟩ => by
    have h1u : (u : ZMod 3) * ↑u⁻¹ = 1 := Units.mul_inv u
    rw [hu, zero_mul] at h1u; exact absurd h1u (by decide)
  have h0 : χ 0 = 0 := χ.map_nonunit h0nu
  have h1 : χ 1 = 1 := χ.map_one
  have hne : χ ≠ 1 := by
    intro h; rw [h] at hχ
    have h1c : (1 : DirichletCharacter ℂ 3).conductor = 1 := DirichletCharacter.conductor_one
    have h3c : (1 : DirichletCharacter ℂ 3).conductor = 3 := hχ
    omega
  have hsq : χ 2 * χ 2 = 1 := by
    rw [← map_mul, show (2 : ZMod 3) * 2 = 1 by decide]; exact h1
  have h2ne : χ 2 ≠ 1 := by
    intro h2; apply hne; ext u
    have hlt : (u : ZMod 3).val < 3 := ZMod.val_lt (u : ZMod 3)
    have hveq : ((u : ZMod 3).val : ZMod 3) = u := ZMod.natCast_zmod_val (u : ZMod 3)
    rw [MulChar.one_apply u.isUnit]
    interval_cases hv : (u : ZMod 3).val
    · exfalso; exact h0nu (by rw [← show ((0 : ℕ) : ZMod 3) = 0 from rfl, hveq]; exact u.isUnit)
    · rw [← hveq]; simp [h1]
    · rw [← hveq]; simp [h2]
  have h2 : χ 2 = -1 := by
    have : (χ 2 - 1) * (χ 2 + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) h2ne
    · linear_combination h
  exact ⟨h0, h1, h2⟩

private lemma LFunction_mod3_em4 (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive)
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    ‖DirichletCharacter.LFunction χ s -
      (1 - (2 : ℂ) ^ (-s) + em4Aq 3 4 s * (4 : ℂ) ^ (-s) - em4Aq 3 5 s * (5 : ℂ) ^ (-s))‖ ≤
      ‖s * (s + 1) * (s + 2) * (s + 3)‖ * (3 : ℝ) ^ (-s.re) *
        ((1 + 1 / 3 : ℝ) ^ (-s.re - 3) + (1 + 2 / 3 : ℝ) ^ (-s.re - 3)) / (720 * (s.re + 3)) := by
  have hp := prim_mod3 χ hχ
  have hL : DirichletCharacter.LFunction χ s =
      (3 : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc (1 : ℕ) 3, χ (a : ZMod 3) *
        HurwitzZeta.hurwitzZeta (((a : ℝ) / (3 : ℝ) : ℝ) : UnitAddCircle) s := by
    rw [DirichletCharacter.LFunction, ZMod.LFunction]
    congr 1; rw [zmod_Icc_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [toAddCircle_of_Icc ha]; push_cast; rfl
  have hexp : ∑ a ∈ Finset.Icc (1 : ℕ) 3, χ (a : ZMod 3) *
      HurwitzZeta.hurwitzZeta (((a : ℝ) / (3 : ℝ) : ℝ) : UnitAddCircle) s =
      HurwitzZeta.hurwitzZeta (((1 : ℝ) / (3 : ℝ) : ℝ) : UnitAddCircle) s -
      HurwitzZeta.hurwitzZeta (((2 : ℝ) / (3 : ℝ) : ℝ) : UnitAddCircle) s := by
    rw [show Finset.Icc (1 : ℕ) 3 = {1, 2, 3} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    have h3z : ((3 : ℕ) : ZMod 3) = 0 := by decide
    rw [show ((1 : ℕ) : ZMod 3) = 1 from rfl, show ((2 : ℕ) : ZMod 3) = 2 from rfl,
      h3z, hp.1, hp.2.1, hp.2.2]
    push_cast; ring
  have he1 := hurwitzZeta_em4_eq (α := 1 / 3) (by norm_num) (by norm_num) hs0 hs1
  have he2 := hurwitzZeta_em4_eq (α := 2 / 3) (by norm_num) (by norm_num) hs0 hs1
  have qt1 := q_mul_em4HzMain (q := 3) (x := 1) (by norm_num) (by norm_num) s
  have qt2 := q_mul_em4HzMain (q := 3) (x := 2) (by norm_num) (by norm_num) s
  norm_num at qt1 qt2
  have hdiff : DirichletCharacter.LFunction χ s -
      (1 - (2 : ℂ) ^ (-s) + em4Aq 3 4 s * (4 : ℂ) ^ (-s) - em4Aq 3 5 s * (5 : ℂ) ^ (-s)) =
      -(s * (s + 1) * (s + 2) * (s + 3)) * ((3 : ℂ) ^ (-s) * (em4Sum (1 / 3) s - em4Sum (2 / 3) s)) := by
    rw [hL, hexp, he1, he2]
    calc (3 : ℂ) ^ (-s) *
          ((em4HzMain (1 / 3) s - s * (s + 1) * (s + 2) * (s + 3) * em4Sum (1 / 3) s) -
           (em4HzMain (2 / 3) s - s * (s + 1) * (s + 2) * (s + 3) * em4Sum (2 / 3) s)) -
          (1 - (2 : ℂ) ^ (-s) + em4Aq 3 4 s * (4 : ℂ) ^ (-s) - em4Aq 3 5 s * (5 : ℂ) ^ (-s))
        = ((3 : ℂ) ^ (-s) * em4HzMain (1 / 3) s - (3 : ℂ) ^ (-s) * em4HzMain (2 / 3) s) -
            (1 - (2 : ℂ) ^ (-s) + em4Aq 3 4 s * (4 : ℂ) ^ (-s) - em4Aq 3 5 s * (5 : ℂ) ^ (-s)) -
            s * (s + 1) * (s + 2) * (s + 3) * ((3 : ℂ) ^ (-s) * (em4Sum (1 / 3) s - em4Sum (2 / 3) s)) := by ring
      _ = _ := by rw [qt1, qt2]; simp; ring
  rw [hdiff, norm_mul (-(s * (s + 1) * (s + 2) * (s + 3))), norm_neg, norm_mul ((3 : ℂ) ^ (-s))]
  have h3n : ‖(3 : ℂ) ^ (-s)‖ = (3 : ℝ) ^ (-s.re) := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.neg_re]
  rw [h3n]
  have hs1n := em4Sum_norm_le (α := 1 / 3) (by norm_num) hs0
  have hs2n := em4Sum_norm_le (α := 2 / 3) (by norm_num) hs0
  have hsum : ‖em4Sum (1 / 3) s - em4Sum (2 / 3) s‖ ≤
      ((1 + 1 / 3 : ℝ) ^ (-s.re - 3) + (1 + 2 / 3 : ℝ) ^ (-s.re - 3)) / (720 * (s.re + 3)) := by
    have htri := norm_sub_le (em4Sum (1 / 3) s) (em4Sum (2 / 3) s)
    rw [add_div]
    linarith
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-s.re)))
    (norm_nonneg (s * (s + 1) * (s + 2) * (s + 3)))
  refine hmul.trans_eq ?_
  ring

private lemma mod3_grid_point_step (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive)
    {t : ℝ} (ht : 1 ≤ t)
    {u2 u4 u5 : ℂ} {e2 e4 e5 : ℝ}
    (hu2 : ‖Complex.exp (-((t * Real.log 2 : ℝ) : ℂ) * I) - u2‖ ≤ e2)
    (hu4 : ‖Complex.exp (-((t * Real.log 4 : ℝ) : ℂ) * I) - u4‖ ≤ e4)
    (hu5 : ‖Complex.exp (-((t * Real.log 5 : ℝ) : ℂ) * I) - u5‖ ≤ e5)
    {B a4 a5 p4b : ℝ}
    (ha4 : ‖em4Aq 3 4 (1 / 2 + (t : ℂ) * I)‖ ≤ a4)
    (ha5 : ‖em4Aq 3 5 (1 / 2 + (t : ℂ) * I)‖ ≤ a5)
    (hp4b : ‖(1 / 2 + (t : ℂ) * I) * (1 / 2 + (t : ℂ) * I + 1) *
      (1 / 2 + (t : ℂ) * I + 2) * (1 / 2 + (t : ℂ) * I + 3)‖ ≤ p4b)
    (hm : B ≤ ‖1 - (1414213 / 2000000 : ℝ) * u2 +
      em4Aq 3 4 (1 / 2 + (t : ℂ) * I) * ((1 / 2 : ℝ) * u4) -
      em4Aq 3 5 (1 / 2 + (t : ℂ) * I) * ((4472135 / 10000000 : ℝ) * u5)‖)
    (hmargin : 1 / 2 + (5 / 10000000 + 707107 / 1000000 * e2) +
      a4 * (1 / 2 * e4) +
      a5 * (5 / 10000000 + 447214 / 1000000 * e5) +
      p4b * (577351 / 1000000 * ((27 / 64 : ℝ) + 27 / 125) / 2520) ≤ B) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + (t : ℂ) * I)‖ := by
  set s : ℂ := 1 / 2 + (t : ℂ) * I
  have hs0 : 0 < s.re := by simp [s]
  have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.im h; simp [s] at this; linarith
  have hsre : s.re = 1 / 2 := by simp [s]
  have hlem := LFunction_mod3_em4 χ hχ hs0 hs1
  rw [hsre] at hlem
  have h3h : (3 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 577351 / 1000000 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    exact inv_sqrt3_bounds.2
  have hp4 : (1 + 1 / 3 : ℝ) ^ (-(1 / 2 : ℝ) - 3) ≤ 27 / 64 := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 1 + 1 / 3) (by norm_num : -(1 / 2 : ℝ) - 3 ≤ -3)
    have h2 : (1 + 1 / 3 : ℝ) ^ (-3 : ℝ) = 27 / 64 := by rw [Real.rpow_neg (by norm_num)]; norm_num
    linarith
  have hp5 : (1 + 2 / 3 : ℝ) ^ (-(1 / 2 : ℝ) - 3) ≤ 27 / 125 := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 1 + 2 / 3) (by norm_num : -(1 / 2 : ℝ) - 3 ≤ -3)
    have h2 : (1 + 2 / 3 : ℝ) ^ (-3 : ℝ) = 27 / 125 := by rw [Real.rpow_neg (by norm_num)]; norm_num
    linarith
  have hrem_le : ‖s * (s + 1) * (s + 2) * (s + 3)‖ * (3 : ℝ) ^ (-(1 / 2 : ℝ)) *
      ((1 + 1 / 3 : ℝ) ^ (-(1 / 2 : ℝ) - 3) + (1 + 2 / 3 : ℝ) ^ (-(1 / 2 : ℝ) - 3)) / (720 * (1 / 2 + 3)) ≤
      p4b * (577351 / 1000000 * ((27 / 64 : ℝ) + 27 / 125) / 2520) := by
    rw [show (720 : ℝ) * (1 / 2 + 3) = 2520 by norm_num]
    have h1 : ‖s * (s + 1) * (s + 2) * (s + 3)‖ * (3 : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((1 + 1 / 3 : ℝ) ^ (-(1 / 2 : ℝ) - 3) + (1 + 2 / 3 : ℝ) ^ (-(1 / 2 : ℝ) - 3)) ≤
        p4b * ((577351 / 1000000 : ℝ) * ((27 / 64 : ℝ) + 27 / 125)) := by
      have hm1 := mul_le_mul hp4b h3h (Real.rpow_nonneg (by norm_num) _) (le_trans (norm_nonneg _) hp4b)
      have hm2 := mul_le_mul hm1 (add_le_add hp4 hp5) (by positivity)
        (mul_nonneg (le_trans (norm_nonneg _) hp4b) (by norm_num))
      linarith
    exact (div_le_div_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 2520)).trans_eq (by ring)
  have herr_pow : ∀ {x : ℝ} {r r' rb err_r : ℝ} {u u' : ℂ} {er : ℝ},
      0 < x → r = (Real.sqrt x)⁻¹ → |r - r'| ≤ err_r → 0 ≤ r' → r' ≤ rb →
      u = Complex.exp (-((t * Real.log x : ℝ) : ℂ) * I) → ‖u - u'‖ ≤ er →
      ‖(x : ℂ) ^ (-s) - (r' : ℂ) * u'‖ ≤ err_r + rb * er := by
    intro x r r' rb err_r u u' er hx hr hrr hr'0 hr'b hu huu
    have hcw : (x : ℂ) ^ (-s) = (r : ℂ) * u := by
      rw [hr, hu]; simpa [s] using cpow_half_it_eq hx t
    rw [hcw]
    have hid : (r : ℂ) * u - (r' : ℂ) * u' = ((r - r' : ℝ) : ℂ) * u + (r' : ℂ) * (u - u') := by
      push_cast; ring
    have hu_n : ‖u‖ = 1 := by rw [hu]; exact norm_exp_neg_I_eq_one _
    calc ‖(r : ℂ) * u - (r' : ℂ) * u'‖
        ≤ ‖((r - r' : ℝ) : ℂ) * u‖ + ‖(r' : ℂ) * (u - u')‖ := by rw [hid]; exact norm_add_le _ _
      _ = |r - r'| * 1 + r' * ‖u - u'‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg hr'0, hu_n]
      _ ≤ err_r + rb * er := by
          have := mul_le_mul hr'b huu (norm_nonneg _) (le_trans hr'0 hr'b)
          linarith
  have he2' : ‖(2 : ℂ) ^ (-s) - (1414213 / 2000000 : ℝ) * u2‖ ≤ 5 / 10000000 + 707107 / 1000000 * e2 :=
    herr_pow (x := 2) (r := (Real.sqrt 2)⁻¹) (r' := 1414213 / 2000000) (rb := 707107 / 1000000)
      (err_r := 5 / 10000000) (er := e2) (by norm_num) rfl
      (abs_le.mpr ⟨by linarith [inv_sqrt2_bounds.1], by linarith [inv_sqrt2_bounds.2]⟩)
      (by norm_num) (by norm_num) rfl hu2
  have he4' : ‖(4 : ℂ) ^ (-s) - (1 / 2 : ℝ) * u4‖ ≤ 1 / 2 * e4 := by
    have := herr_pow (x := 4) (r := (Real.sqrt 4)⁻¹) (r' := 1 / 2) (rb := 1 / 2)
      (err_r := 0) (er := e4) (by norm_num) rfl
      (by rw [inv_sqrt4_eq]; norm_num)
      (by norm_num) (by norm_num) rfl hu4
    simpa using this
  have he5' : ‖(5 : ℂ) ^ (-s) - (4472135 / 10000000 : ℝ) * u5‖ ≤ 5 / 10000000 + 447214 / 1000000 * e5 :=
    herr_pow (x := 5) (r := (Real.sqrt 5)⁻¹) (r' := 4472135 / 10000000) (rb := 447214 / 1000000)
      (err_r := 5 / 10000000) (er := e5) (by norm_num) rfl
      (abs_le.mpr ⟨by linarith [inv_sqrt5_bounds.1], by linarith [inv_sqrt5_bounds.2]⟩)
      (by norm_num) (by norm_num) rfl hu5
  set M_exact := 1 - (2 : ℂ) ^ (-s) + em4Aq 3 4 s * (4 : ℂ) ^ (-s) - em4Aq 3 5 s * (5 : ℂ) ^ (-s)
  set M_app := 1 - (1414213 / 2000000 : ℝ) * u2 +
    em4Aq 3 4 s * ((1 / 2 : ℝ) * u4) - em4Aq 3 5 s * ((4472135 / 10000000 : ℝ) * u5)
  have hMdiff : ‖M_exact - M_app‖ ≤ (5 / 10000000 + 707107 / 1000000 * e2) +
      a4 * (1 / 2 * e4) +
      a5 * (5 / 10000000 + 447214 / 1000000 * e5) := by
    have hid : M_exact - M_app = -((2 : ℂ) ^ (-s) - (1414213 / 2000000 : ℝ) * u2) +
        (em4Aq 3 4 s * ((4 : ℂ) ^ (-s) - (1 / 2 : ℝ) * u4) -
         em4Aq 3 5 s * ((5 : ℂ) ^ (-s) - (4472135 / 10000000 : ℝ) * u5)) := by
      dsimp [M_exact, M_app]; ring
    rw [hid]
    have t1 := norm_add_le (-((2 : ℂ) ^ (-s) - (1414213 / 2000000 : ℝ) * u2))
      (em4Aq 3 4 s * ((4 : ℂ) ^ (-s) - (1 / 2 : ℝ) * u4) -
       em4Aq 3 5 s * ((5 : ℂ) ^ (-s) - (4472135 / 10000000 : ℝ) * u5))
    have t2 := norm_sub_le (em4Aq 3 4 s * ((4 : ℂ) ^ (-s) - (1 / 2 : ℝ) * u4))
      (em4Aq 3 5 s * ((5 : ℂ) ^ (-s) - (4472135 / 10000000 : ℝ) * u5))
    rw [norm_neg] at t1
    rw [norm_mul, norm_mul] at t2
    have m4 := mul_le_mul ha4 he4' (norm_nonneg _) (le_trans (norm_nonneg _) ha4)
    have m5 := mul_le_mul ha5 he5' (norm_nonneg _) (le_trans (norm_nonneg _) ha5)
    linarith
  have hrev1 := norm_sub_norm_le M_app M_exact
  have hrev2 := norm_sub_norm_le M_exact (DirichletCharacter.LFunction χ s)
  rw [norm_sub_rev M_app M_exact] at hrev1
  rw [norm_sub_rev M_exact (DirichletCharacter.LFunction χ s)] at hrev2
  linarith


private lemma cis2_2_0 :
    ‖Complex.exp (-((1 : ℝ) * Real.log 2 : ℝ) * I) - ((((76913 / 100000 : ℝ) : ℂ) + ((-12779 / 20000 : ℝ) : ℂ) * I))‖ ≤ (207 / 1000000 : ℝ) := by
  have hlog := log2_bounds
  have hd : |((1 : ℝ) * Real.log 2) / 16 - (1083 / 25000 : ℝ)| ≤ (9 / 5000000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (1083 / 25000 : ℝ)) (c0 := (49953 / 50000 : ℝ)) (s0 := (-4331 / 100000 : ℝ))
    (c1 := (12453 / 12500 : ℝ)) (s1 := (-4327 / 50000 : ℝ)) (c2 := (197 / 200 : ℝ)) (s2 := (-17243 / 100000 : ℝ))
    (c3 := (94049 / 100000 : ℝ)) (s3 := (-33969 / 100000 : ℝ)) (c4 := (76913 / 100000 : ℝ)) (s4 := (-12779 / 20000 : ℝ))
    (ε0 := (73 / 10000000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis2_2_step :
    ‖Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I))‖ ≤ (193 / 1000000 : ℝ) := by
  have hlog := log2_bounds
  have hd : |((1 / 5 : ℝ) * Real.log 2) / 16 - (433 / 50000 : ℝ)| ≤ (11 / 2500000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (433 / 50000 : ℝ)) (c0 := (24999 / 25000 : ℝ)) (s0 := (-433 / 50000 : ℝ))
    (c1 := (6249 / 6250 : ℝ)) (s1 := (-433 / 25000 : ℝ)) (c2 := (49969 / 50000 : ℝ)) (s2 := (-3463 / 100000 : ℝ))
    (c3 := (24939 / 25000 : ℝ)) (s3 := (-3461 / 50000 : ℝ)) (c4 := (99033 / 100000 : ℝ)) (s4 := (-1381 / 10000 : ℝ))
    (ε0 := (71 / 10000000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis2_2_1 :
    ‖Complex.exp (-((6 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((13469 / 20000 : ℝ) : ℂ) + ((-73899 / 100000 : ℝ) : ℂ) * I))‖ ≤ (203 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((6 / 5 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((1 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis2_2_0 cis2_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((76913 / 100000 : ℝ) : ℂ) + ((-12779 / 20000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((13469 / 20000 : ℝ) : ℂ) + ((-73899 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis2_2_2 :
    ‖Complex.exp (-((7 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((7061 / 12500 : ℝ) : ℂ) + ((-16497 / 20000 : ℝ) : ℂ) * I))‖ ≤ (121 / 200000 : ℝ) := by
  have hexp : Complex.exp (-((7 / 5 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((6 / 5 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis2_2_1 cis2_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((13469 / 20000 : ℝ) : ℂ) + ((-73899 / 100000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((7061 / 12500 : ℝ) : ℂ) + ((-16497 / 20000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis2_2_3 :
    ‖Complex.exp (-((8 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((44551 / 100000 : ℝ) : ℂ) + ((-5593 / 6250 : ℝ) : ℂ) * I))‖ ≤ (403 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((8 / 5 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((7 / 5 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 125000 : ℝ)) cis2_2_2 cis2_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((7061 / 12500 : ℝ) : ℂ) + ((-16497 / 20000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((44551 / 100000 : ℝ) : ℂ) + ((-5593 / 6250 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis2_2_4 :
    ‖Complex.exp (-((9 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((15881 / 50000 : ℝ) : ℂ) + ((-3791 / 4000 : ℝ) : ℂ) * I))‖ ≤ (1003 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((9 / 5 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((8 / 5 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 1000000 : ℝ)) cis2_2_3 cis2_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((44551 / 100000 : ℝ) : ℂ) + ((-5593 / 6250 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((15881 / 50000 : ℝ) : ℂ) + ((-3791 / 4000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis2_2_5 :
    ‖Complex.exp (-((2 : ℝ) * Real.log 2 : ℝ) * I) - ((((9183 / 50000 : ℝ) : ℂ) + ((-19649 / 20000 : ℝ) : ℂ) * I))‖ ≤ (601 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((2 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((9 / 5 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis2_2_4 cis2_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((15881 / 50000 : ℝ) : ℂ) + ((-3791 / 4000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((9183 / 50000 : ℝ) : ℂ) + ((-19649 / 20000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis2_2_6 :
    ‖Complex.exp (-((11 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((4621 / 100000 : ℝ) : ℂ) + ((-99831 / 100000 : ℝ) : ℂ) * I))‖ ≤ (1401 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((11 / 5 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((2 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis2_2_5 cis2_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((9183 / 50000 : ℝ) : ℂ) + ((-19649 / 20000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((4621 / 100000 : ℝ) : ℂ) + ((-99831 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis2_2_7 :
    ‖Complex.exp (-((12 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((-921 / 10000 : ℝ) : ℂ) + ((-6219 / 6250 : ℝ) : ℂ) * I))‖ ≤ (1 / 625 : ℝ) := by
  have hexp : Complex.exp (-((12 / 5 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((11 / 5 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis2_2_6 cis2_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((4621 / 100000 : ℝ) : ℂ) + ((-99831 / 100000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((-921 / 10000 : ℝ) : ℂ) + ((-6219 / 6250 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis2_2_8 :
    ‖Complex.exp (-((13 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((-11431 / 50000 : ℝ) : ℂ) + ((-9727 / 10000 : ℝ) : ℂ) * I))‖ ≤ (1799 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((13 / 5 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((12 / 5 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis2_2_7 cis2_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-921 / 10000 : ℝ) : ℂ) + ((-6219 / 6250 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((-11431 / 50000 : ℝ) : ℂ) + ((-9727 / 10000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis2_2_9 :
    ‖Complex.exp (-((14 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((-18037 / 50000 : ℝ) : ℂ) + ((-23293 / 25000 : ℝ) : ℂ) * I))‖ ≤ (399 / 200000 : ℝ) := by
  have hexp : Complex.exp (-((14 / 5 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((13 / 5 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 1000000 : ℝ)) cis2_2_8 cis2_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-11431 / 50000 : ℝ) : ℂ) + ((-9727 / 10000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((-18037 / 50000 : ℝ) : ℂ) + ((-23293 / 25000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis2_2_10 :
    ‖Complex.exp (-((3 : ℝ) * Real.log 2 : ℝ) * I) - ((((-3037 / 6250 : ℝ) : ℂ) + ((-87289 / 100000 : ℝ) : ℂ) * I))‖ ≤ (2193 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((3 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((14 / 5 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cis2_2_9 cis2_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-18037 / 50000 : ℝ) : ℂ) + ((-23293 / 25000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((-3037 / 6250 : ℝ) : ℂ) + ((-87289 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis2_2_11 :
    ‖Complex.exp (-((16 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((-60177 / 100000 : ℝ) : ℂ) + ((-39867 / 50000 : ℝ) : ℂ) * I))‖ ≤ (2393 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((16 / 5 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((3 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis2_2_10 cis2_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-3037 / 6250 : ℝ) : ℂ) + ((-87289 / 100000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((-60177 / 100000 : ℝ) : ℂ) + ((-39867 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis2_2_12 :
    ‖Complex.exp (-((17 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((-35303 / 50000 : ℝ) : ℂ) + ((-70653 / 100000 : ℝ) : ℂ) * I))‖ ≤ (519 / 200000 : ℝ) := by
  have hexp : Complex.exp (-((17 / 5 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((16 / 5 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (9 / 1000000 : ℝ)) cis2_2_11 cis2_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-60177 / 100000 : ℝ) : ℂ) + ((-39867 / 50000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((-35303 / 50000 : ℝ) : ℂ) + ((-70653 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis2_2_13 :
    ‖Complex.exp (-((18 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((-498 / 625 : ℝ) : ℂ) + ((-60219 / 100000 : ℝ) : ℂ) * I))‖ ≤ (1397 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((18 / 5 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((17 / 5 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis2_2_12 cis2_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-35303 / 50000 : ℝ) : ℂ) + ((-70653 / 100000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((-498 / 625 : ℝ) : ℂ) + ((-60219 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis2_2_14 :
    ‖Complex.exp (-((19 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((-43613 / 50000 : ℝ) : ℂ) + ((-48633 / 100000 : ℝ) : ℂ) * I))‖ ≤ (2991 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((19 / 5 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((18 / 5 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis2_2_13 cis2_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-498 / 625 : ℝ) : ℂ) + ((-60219 / 100000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((-43613 / 50000 : ℝ) : ℂ) + ((-48633 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis2_2_15 :
    ‖Complex.exp (-((4 : ℝ) * Real.log 2 : ℝ) * I) - ((((-93099 / 100000 : ℝ) : ℂ) + ((-36117 / 100000 : ℝ) : ℂ) * I))‖ ≤ (3189 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((4 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((19 / 5 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cis2_2_14 cis2_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-43613 / 50000 : ℝ) : ℂ) + ((-48633 / 100000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((-93099 / 100000 : ℝ) : ℂ) + ((-36117 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis2_2_16 :
    ‖Complex.exp (-((21 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((-48593 / 50000 : ℝ) : ℂ) + ((-22911 / 100000 : ℝ) : ℂ) * I))‖ ≤ (339 / 100000 : ℝ) := by
  have hexp : Complex.exp (-((21 / 5 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((4 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 125000 : ℝ)) cis2_2_15 cis2_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-93099 / 100000 : ℝ) : ℂ) + ((-36117 / 100000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((-48593 / 50000 : ℝ) : ℂ) + ((-22911 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis2_2_17 :
    ‖Complex.exp (-((22 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((-9941 / 10000 : ℝ) : ℂ) + ((-2317 / 25000 : ℝ) : ℂ) * I))‖ ≤ (1793 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((22 / 5 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((21 / 5 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 1000000 : ℝ)) cis2_2_16 cis2_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-48593 / 50000 : ℝ) : ℂ) + ((-22911 / 100000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((-9941 / 10000 : ℝ) : ℂ) + ((-2317 / 25000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis2_2_18 :
    ‖Complex.exp (-((23 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((-99729 / 100000 : ℝ) : ℂ) + ((91 / 2000 : ℝ) : ℂ) * I))‖ ≤ (757 / 200000 : ℝ) := by
  have hexp : Complex.exp (-((23 / 5 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((22 / 5 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis2_2_17 cis2_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-9941 / 10000 : ℝ) : ℂ) + ((-2317 / 25000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((-99729 / 100000 : ℝ) : ℂ) + ((91 / 2000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis2_2_19 :
    ‖Complex.exp (-((24 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((-12267 / 12500 : ℝ) : ℂ) + ((18279 / 100000 : ℝ) : ℂ) * I))‖ ≤ (797 / 200000 : ℝ) := by
  have hexp : Complex.exp (-((24 / 5 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((23 / 5 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis2_2_18 cis2_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-99729 / 100000 : ℝ) : ℂ) + ((91 / 2000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((-12267 / 12500 : ℝ) : ℂ) + ((18279 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis2_2_20 :
    ‖Complex.exp (-((5 : ℝ) * Real.log 2 : ℝ) * I) - ((((-94663 / 100000 : ℝ) : ℂ) + ((6331 / 20000 : ℝ) : ℂ) * I))‖ ≤ (4183 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((5 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((24 / 5 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cis2_2_19 cis2_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-12267 / 12500 : ℝ) : ℂ) + ((18279 / 100000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((-94663 / 100000 : ℝ) : ℂ) + ((6331 / 20000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis2_2_21 :
    ‖Complex.exp (-((26 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((-2793 / 3125 : ℝ) : ℂ) + ((22211 / 50000 : ℝ) : ℂ) * I))‖ ≤ (2189 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((26 / 5 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((5 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 500000 : ℝ)) cis2_2_20 cis2_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-94663 / 100000 : ℝ) : ℂ) + ((6331 / 20000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((-2793 / 3125 : ℝ) : ℂ) + ((22211 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis2_2_22 :
    ‖Complex.exp (-((27 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((-82377 / 100000 : ℝ) : ℂ) + ((11267 / 20000 : ℝ) : ℂ) * I))‖ ≤ (183 / 40000 : ℝ) := by
  have hexp : Complex.exp (-((27 / 5 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((26 / 5 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis2_2_21 cis2_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-2793 / 3125 : ℝ) : ℂ) + ((22211 / 50000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((-82377 / 100000 : ℝ) : ℂ) + ((11267 / 20000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis2_2_23 :
    ‖Complex.exp (-((28 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((-73801 / 100000 : ℝ) : ℂ) + ((67167 / 100000 : ℝ) : ℂ) * I))‖ ≤ (2389 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((28 / 5 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((27 / 5 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 100000 : ℝ)) cis2_2_22 cis2_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-82377 / 100000 : ℝ) : ℂ) + ((11267 / 20000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((-73801 / 100000 : ℝ) : ℂ) + ((67167 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis4_4_0 :
    ‖Complex.exp (-((1 : ℝ) * Real.log 4 : ℝ) * I) - ((((18351 / 100000 : ℝ) : ℂ) + ((-98291 / 100000 : ℝ) : ℂ) * I))‖ ≤ (3 / 10000 : ℝ) := by
  have hlog := log4_bounds
  have hd : |((1 : ℝ) * Real.log 4) / 16 - (1083 / 12500 : ℝ)| ≤ (7 / 2000000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (1083 / 12500 : ℝ)) (c0 := (12453 / 12500 : ℝ)) (s0 := (-8653 / 100000 : ℝ))
    (c1 := (98501 / 100000 : ℝ)) (s1 := (-17241 / 100000 : ℝ)) (c2 := (23513 / 25000 : ℝ)) (s2 := (-6793 / 20000 : ℝ))
    (c3 := (38461 / 50000 : ℝ)) (s3 := (-6389 / 10000 : ℝ)) (c4 := (18351 / 100000 : ℝ)) (s4 := (-98291 / 100000 : ℝ))
    (ε0 := (149 / 10000000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis4_4_step :
    ‖Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I))‖ ≤ (51 / 200000 : ℝ) := by
  have hlog := log4_bounds
  have hd : |((1 / 5 : ℝ) * Real.log 4) / 16 - (1733 / 100000 : ℝ)| ≤ (7 / 5000000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (1733 / 100000 : ℝ)) (c0 := (6249 / 6250 : ℝ)) (s0 := (-1733 / 100000 : ℝ))
    (c1 := (49969 / 50000 : ℝ)) (s1 := (-693 / 20000 : ℝ)) (c2 := (24939 / 25000 : ℝ)) (s2 := (-3463 / 50000 : ℝ))
    (c3 := (99033 / 100000 : ℝ)) (s3 := (-6909 / 50000 : ℝ)) (c4 := (48083 / 50000 : ℝ)) (s4 := (-27369 / 100000 : ℝ))
    (ε0 := (61 / 5000000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis4_4_1 :
    ‖Complex.exp (-((6 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((-4627 / 50000 : ℝ) : ℂ) + ((-19909 / 20000 : ℝ) : ℂ) * I))‖ ≤ (557 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((6 / 5 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((1 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 500000 : ℝ)) cis4_4_0 cis4_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((18351 / 100000 : ℝ) : ℂ) + ((-98291 / 100000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((-4627 / 50000 : ℝ) : ℂ) + ((-19909 / 20000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis4_4_2 :
    ‖Complex.exp (-((7 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((-2259 / 6250 : ℝ) : ℂ) + ((-23299 / 25000 : ℝ) : ℂ) * I))‖ ≤ (819 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((7 / 5 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((6 / 5 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis4_4_1 cis4_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-4627 / 50000 : ℝ) : ℂ) + ((-19909 / 20000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((-2259 / 6250 : ℝ) : ℂ) + ((-23299 / 25000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis4_4_3 :
    ‖Complex.exp (-((8 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((-12053 / 20000 : ℝ) : ℂ) + ((-79731 / 100000 : ℝ) : ℂ) * I))‖ ≤ (1079 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((8 / 5 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((7 / 5 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cis4_4_2 cis4_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-2259 / 6250 : ℝ) : ℂ) + ((-23299 / 25000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((-12053 / 20000 : ℝ) : ℂ) + ((-79731 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis4_4_4 :
    ‖Complex.exp (-((9 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((-2493 / 3125 : ℝ) : ℂ) + ((-3009 / 5000 : ℝ) : ℂ) * I))‖ ≤ (1337 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((9 / 5 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((8 / 5 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 1000000 : ℝ)) cis4_4_3 cis4_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-12053 / 20000 : ℝ) : ℂ) + ((-79731 / 100000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((-2493 / 3125 : ℝ) : ℂ) + ((-3009 / 5000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis4_4_5 :
    ‖Complex.exp (-((2 : ℝ) * Real.log 4 : ℝ) * I) - ((((-23297 / 25000 : ℝ) : ℂ) + ((-36039 / 100000 : ℝ) : ℂ) * I))‖ ≤ (319 / 200000 : ℝ) := by
  have hexp : Complex.exp (-((2 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((9 / 5 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 1000000 : ℝ)) cis4_4_4 cis4_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-2493 / 3125 : ℝ) : ℂ) + ((-3009 / 5000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((-23297 / 25000 : ℝ) : ℂ) + ((-36039 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis4_4_6 :
    ‖Complex.exp (-((11 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((-99479 / 100000 : ℝ) : ℂ) + ((-9153 / 100000 : ℝ) : ℂ) * I))‖ ≤ (1857 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((11 / 5 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((2 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis4_4_5 cis4_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-23297 / 25000 : ℝ) : ℂ) + ((-36039 / 100000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((-99479 / 100000 : ℝ) : ℂ) + ((-9153 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis4_4_7 :
    ‖Complex.exp (-((12 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((-9817 / 10000 : ℝ) : ℂ) + ((2303 / 12500 : ℝ) : ℂ) * I))‖ ≤ (529 / 250000 : ℝ) := by
  have hexp : Complex.exp (-((12 / 5 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((11 / 5 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis4_4_6 cis4_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-99479 / 100000 : ℝ) : ℂ) + ((-9153 / 100000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((-9817 / 10000 : ℝ) : ℂ) + ((2303 / 12500 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis4_4_8 :
    ‖Complex.exp (-((13 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((-22341 / 25000 : ℝ) : ℂ) + ((22293 / 50000 : ℝ) : ℂ) * I))‖ ≤ (2377 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((13 / 5 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((12 / 5 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis4_4_7 cis4_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-9817 / 10000 : ℝ) : ℂ) + ((2303 / 12500 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((-22341 / 25000 : ℝ) : ℂ) + ((22293 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis4_4_9 :
    ‖Complex.exp (-((14 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((-14747 / 20000 : ℝ) : ℂ) + ((13467 / 20000 : ℝ) : ℂ) * I))‖ ≤ (2637 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((14 / 5 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((13 / 5 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cis4_4_8 cis4_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-22341 / 25000 : ℝ) : ℂ) + ((22293 / 50000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((-14747 / 20000 : ℝ) : ℂ) + ((13467 / 20000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis4_4_10 :
    ‖Complex.exp (-((3 : ℝ) * Real.log 4 : ℝ) * I) - ((((-52479 / 100000 : ℝ) : ℂ) + ((42467 / 50000 : ℝ) : ℂ) * I))‖ ≤ (1447 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((3 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((14 / 5 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 500000 : ℝ)) cis4_4_9 cis4_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-14747 / 20000 : ℝ) : ℂ) + ((13467 / 20000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((-52479 / 100000 : ℝ) : ℂ) + ((42467 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis4_4_11 :
    ‖Complex.exp (-((16 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((-27221 / 100000 : ℝ) : ℂ) + ((96041 / 100000 : ℝ) : ℂ) * I))‖ ≤ (3157 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((16 / 5 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((3 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 125000 : ℝ)) cis4_4_10 cis4_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-52479 / 100000 : ℝ) : ℂ) + ((42467 / 50000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((-27221 / 100000 : ℝ) : ℂ) + ((96041 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis4_4_12 :
    ‖Complex.exp (-((17 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((27 / 25000 : ℝ) : ℂ) + ((99809 / 100000 : ℝ) : ℂ) * I))‖ ≤ (683 / 200000 : ℝ) := by
  have hexp : Complex.exp (-((17 / 5 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((16 / 5 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 1000000 : ℝ)) cis4_4_11 cis4_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-27221 / 100000 : ℝ) : ℂ) + ((96041 / 100000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((27 / 25000 : ℝ) : ℂ) + ((99809 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis4_4_13 :
    ‖Complex.exp (-((18 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((27421 / 100000 : ℝ) : ℂ) + ((95953 / 100000 : ℝ) : ℂ) * I))‖ ≤ (3677 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((18 / 5 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((17 / 5 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis4_4_12 cis4_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((27 / 25000 : ℝ) : ℂ) + ((99809 / 100000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((27421 / 100000 : ℝ) : ℂ) + ((95953 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis4_4_14 :
    ‖Complex.exp (-((19 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((52631 / 100000 : ℝ) : ℂ) + ((84769 / 100000 : ℝ) : ℂ) * I))‖ ≤ (3937 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((19 / 5 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((18 / 5 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis4_4_13 cis4_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((27421 / 100000 : ℝ) : ℂ) + ((95953 / 100000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((52631 / 100000 : ℝ) : ℂ) + ((84769 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis4_4_15 :
    ‖Complex.exp (-((4 : ℝ) * Real.log 4 : ℝ) * I) - ((((36907 / 50000 : ℝ) : ℂ) + ((33557 / 50000 : ℝ) : ℂ) * I))‖ ≤ (4201 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((4 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((19 / 5 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (9 / 1000000 : ℝ)) cis4_4_14 cis4_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((52631 / 100000 : ℝ) : ℂ) + ((84769 / 100000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((36907 / 50000 : ℝ) : ℂ) + ((33557 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis4_4_16 :
    ‖Complex.exp (-((21 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((11169 / 12500 : ℝ) : ℂ) + ((44339 / 100000 : ℝ) : ℂ) * I))‖ ≤ (279 / 62500 : ℝ) := by
  have hexp : Complex.exp (-((21 / 5 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((4 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 125000 : ℝ)) cis4_4_15 cis4_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((36907 / 50000 : ℝ) : ℂ) + ((33557 / 50000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((11169 / 12500 : ℝ) : ℂ) + ((44339 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis4_4_17 :
    ‖Complex.exp (-((22 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((98061 / 100000 : ℝ) : ℂ) + ((2273 / 12500 : ℝ) : ℂ) * I))‖ ≤ (2363 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((22 / 5 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((21 / 5 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis4_4_16 cis4_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((11169 / 12500 : ℝ) : ℂ) + ((44339 / 100000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((98061 / 100000 : ℝ) : ℂ) + ((2273 / 12500 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis4_4_18 :
    ‖Complex.exp (-((23 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((49639 / 50000 : ℝ) : ℂ) + ((-9351 / 100000 : ℝ) : ℂ) * I))‖ ≤ (1247 / 250000 : ℝ) := by
  have hexp : Complex.exp (-((23 / 5 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((22 / 5 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis4_4_17 cis4_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((98061 / 100000 : ℝ) : ℂ) + ((2273 / 12500 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((49639 / 50000 : ℝ) : ℂ) + ((-9351 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis4_4_19 :
    ‖Complex.exp (-((24 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((5807 / 6250 : ℝ) : ℂ) + ((-9041 / 25000 : ℝ) : ℂ) * I))‖ ≤ (5249 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((24 / 5 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((23 / 5 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis4_4_18 cis4_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((49639 / 50000 : ℝ) : ℂ) + ((-9351 / 100000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((5807 / 6250 : ℝ) : ℂ) + ((-9041 / 25000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis4_4_20 :
    ‖Complex.exp (-((5 : ℝ) * Real.log 4 : ℝ) * I) - ((((19863 / 25000 : ℝ) : ℂ) + ((-60207 / 100000 : ℝ) : ℂ) * I))‖ ≤ (5509 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((5 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((24 / 5 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cis4_4_19 cis4_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((5807 / 6250 : ℝ) : ℂ) + ((-9041 / 25000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((19863 / 25000 : ℝ) : ℂ) + ((-60207 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis4_4_21 :
    ‖Complex.exp (-((26 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((7491 / 12500 : ℝ) : ℂ) + ((-19911 / 25000 : ℝ) : ℂ) * I))‖ ≤ (721 / 125000 : ℝ) := by
  have hexp : Complex.exp (-((26 / 5 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((5 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis4_4_20 cis4_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((19863 / 25000 : ℝ) : ℂ) + ((-60207 / 100000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((7491 / 12500 : ℝ) : ℂ) + ((-19911 / 25000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis4_4_22 :
    ‖Complex.exp (-((27 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((35833 / 100000 : ℝ) : ℂ) + ((-2906 / 3125 : ℝ) : ℂ) * I))‖ ≤ (6029 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((27 / 5 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((26 / 5 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis4_4_21 cis4_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((7491 / 12500 : ℝ) : ℂ) + ((-19911 / 25000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((35833 / 100000 : ℝ) : ℂ) + ((-2906 / 3125 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis4_4_23 :
    ‖Complex.exp (-((28 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((563 / 6250 : ℝ) : ℂ) + ((-49617 / 50000 : ℝ) : ℂ) * I))‖ ≤ (393 / 62500 : ℝ) := by
  have hexp : Complex.exp (-((28 / 5 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((27 / 5 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis4_4_22 cis4_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((35833 / 100000 : ℝ) : ℂ) + ((-2906 / 3125 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((563 / 6250 : ℝ) : ℂ) + ((-49617 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_5_0 :
    ‖Complex.exp (-((1 : ℝ) * Real.log 5 : ℝ) * I) - ((((-3861 / 100000 : ℝ) : ℂ) + ((-99917 / 100000 : ℝ) : ℂ) * I))‖ ≤ (3 / 15625 : ℝ) := by
  have hlog := log5_bounds
  have hd : |((1 : ℝ) * Real.log 5) / 16 - (10059 / 100000 : ℝ)| ≤ (1 / 2500000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (10059 / 100000 : ℝ)) (c0 := (49747 / 50000 : ℝ)) (s0 := (-5021 / 50000 : ℝ))
    (c1 := (48991 / 50000 : ℝ)) (s1 := (-9991 / 50000 : ℝ)) (c2 := (23003 / 25000 : ℝ)) (s2 := (-19579 / 50000 : ℝ))
    (c3 := (69329 / 100000 : ℝ)) (s3 := (-3603 / 5000 : ℝ)) (c4 := (-3861 / 100000 : ℝ)) (s4 := (-99917 / 100000 : ℝ))
    (ε0 := (71 / 10000000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis5_5_step :
    ‖Complex.exp (-((1 / 5 : ℝ) * Real.log 5 : ℝ) * I) - ((((47427 / 50000 : ℝ) : ℂ) + ((-7909 / 25000 : ℝ) : ℂ) * I))‖ ≤ (137 / 500000 : ℝ) := by
  have hlog := log5_bounds
  have hd : |((1 / 5 : ℝ) * Real.log 5) / 16 - (503 / 25000 : ℝ)| ≤ (21 / 10000000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (503 / 25000 : ℝ)) (c0 := (99979 / 100000 : ℝ)) (s0 := (-503 / 25000 : ℝ))
    (c1 := (49959 / 50000 : ℝ)) (s1 := (-4023 / 100000 : ℝ)) (c2 := (49837 / 50000 : ℝ)) (s2 := (-8039 / 100000 : ℝ))
    (c3 := (98703 / 100000 : ℝ)) (s3 := (-8013 / 50000 : ℝ)) (c4 := (47427 / 50000 : ℝ)) (s4 := (-7909 / 25000 : ℝ))
    (ε0 := (111 / 10000000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis5_5_1 :
    ‖Complex.exp (-((6 / 5 : ℝ) * Real.log 5 : ℝ) * I) - ((((-4409 / 12500 : ℝ) : ℂ) + ((-46777 / 50000 : ℝ) : ℂ) * I))‖ ≤ (469 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((6 / 5 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((1 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 1000000 : ℝ)) cis5_5_0 cis5_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-3861 / 100000 : ℝ) : ℂ) + ((-99917 / 100000 : ℝ) : ℂ) * I)) * ((((47427 / 50000 : ℝ) : ℂ) + ((-7909 / 25000 : ℝ) : ℂ) * I)) - ((((-4409 / 12500 : ℝ) : ℂ) + ((-46777 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_5_2 :
    ‖Complex.exp (-((7 / 5 : ℝ) * Real.log 5 : ℝ) * I) - ((((-31527 / 50000 : ℝ) : ℂ) + ((-77581 / 100000 : ℝ) : ℂ) * I))‖ ≤ (187 / 250000 : ℝ) := by
  have hexp : Complex.exp (-((7 / 5 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((6 / 5 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cis5_5_1 cis5_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-4409 / 12500 : ℝ) : ℂ) + ((-46777 / 50000 : ℝ) : ℂ) * I)) * ((((47427 / 50000 : ℝ) : ℂ) + ((-7909 / 25000 : ℝ) : ℂ) * I)) - ((((-31527 / 50000 : ℝ) : ℂ) + ((-77581 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_5_3 :
    ‖Complex.exp (-((8 / 5 : ℝ) * Real.log 5 : ℝ) * I) - ((((-84353 / 100000 : ℝ) : ℂ) + ((-53641 / 100000 : ℝ) : ℂ) * I))‖ ≤ (513 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((8 / 5 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((7 / 5 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis5_5_2 cis5_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-31527 / 50000 : ℝ) : ℂ) + ((-77581 / 100000 : ℝ) : ℂ) * I)) * ((((47427 / 50000 : ℝ) : ℂ) + ((-7909 / 25000 : ℝ) : ℂ) * I)) - ((((-84353 / 100000 : ℝ) : ℂ) + ((-53641 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_5_4 :
    ‖Complex.exp (-((9 / 5 : ℝ) * Real.log 5 : ℝ) * I) - ((((-48491 / 50000 : ℝ) : ℂ) + ((-4839 / 20000 : ℝ) : ℂ) * I))‖ ≤ (163 / 125000 : ℝ) := by
  have hexp : Complex.exp (-((9 / 5 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((8 / 5 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis5_5_3 cis5_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-84353 / 100000 : ℝ) : ℂ) + ((-53641 / 100000 : ℝ) : ℂ) * I)) * ((((47427 / 50000 : ℝ) : ℂ) + ((-7909 / 25000 : ℝ) : ℂ) * I)) - ((((-48491 / 50000 : ℝ) : ℂ) + ((-4839 / 20000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_5_5 :
    ‖Complex.exp (-((2 : ℝ) * Real.log 5 : ℝ) * I) - ((((-49823 / 50000 : ℝ) : ℂ) + ((7731 / 100000 : ℝ) : ℂ) * I))‖ ≤ (317 / 200000 : ℝ) := by
  have hexp : Complex.exp (-((2 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((9 / 5 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis5_5_4 cis5_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-48491 / 50000 : ℝ) : ℂ) + ((-4839 / 20000 : ℝ) : ℂ) * I)) * ((((47427 / 50000 : ℝ) : ℂ) + ((-7909 / 25000 : ℝ) : ℂ) * I)) - ((((-49823 / 50000 : ℝ) : ℂ) + ((7731 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_5_6 :
    ‖Complex.exp (-((11 / 5 : ℝ) * Real.log 5 : ℝ) * I) - ((((-11509 / 12500 : ℝ) : ℂ) + ((38857 / 100000 : ℝ) : ℂ) * I))‖ ≤ (933 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((11 / 5 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((2 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis5_5_5 cis5_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-49823 / 50000 : ℝ) : ℂ) + ((7731 / 100000 : ℝ) : ℂ) * I)) * ((((47427 / 50000 : ℝ) : ℂ) + ((-7909 / 25000 : ℝ) : ℂ) * I)) - ((((-11509 / 12500 : ℝ) : ℂ) + ((38857 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_5_7 :
    ‖Complex.exp (-((12 / 5 : ℝ) * Real.log 5 : ℝ) * I) - ((((-75041 / 100000 : ℝ) : ℂ) + ((13197 / 20000 : ℝ) : ℂ) * I))‖ ≤ (429 / 200000 : ℝ) := by
  have hexp : Complex.exp (-((12 / 5 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((11 / 5 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cis5_5_6 cis5_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-11509 / 12500 : ℝ) : ℂ) + ((38857 / 100000 : ℝ) : ℂ) * I)) * ((((47427 / 50000 : ℝ) : ℂ) + ((-7909 / 25000 : ℝ) : ℂ) * I)) - ((((-75041 / 100000 : ℝ) : ℂ) + ((13197 / 20000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_5_8 :
    ‖Complex.exp (-((13 / 5 : ℝ) * Real.log 5 : ℝ) * I) - ((((-1572 / 3125 : ℝ) : ℂ) + ((86329 / 100000 : ℝ) : ℂ) * I))‖ ≤ (2427 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((13 / 5 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((12 / 5 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 125000 : ℝ)) cis5_5_7 cis5_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-75041 / 100000 : ℝ) : ℂ) + ((13197 / 20000 : ℝ) : ℂ) * I)) * ((((47427 / 50000 : ℝ) : ℂ) + ((-7909 / 25000 : ℝ) : ℂ) * I)) - ((((-1572 / 3125 : ℝ) : ℂ) + ((86329 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_5_9 :
    ‖Complex.exp (-((14 / 5 : ℝ) * Real.log 5 : ℝ) * I) - ((((-5101 / 25000 : ℝ) : ℂ) + ((97801 / 100000 : ℝ) : ℂ) * I))‖ ≤ (677 / 250000 : ℝ) := by
  have hexp : Complex.exp (-((14 / 5 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((13 / 5 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis5_5_8 cis5_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-1572 / 3125 : ℝ) : ℂ) + ((86329 / 100000 : ℝ) : ℂ) * I)) * ((((47427 / 50000 : ℝ) : ℂ) + ((-7909 / 25000 : ℝ) : ℂ) * I)) - ((((-5101 / 25000 : ℝ) : ℂ) + ((97801 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_5_10 :
    ‖Complex.exp (-((3 : ℝ) * Real.log 5 : ℝ) * I) - ((((5793 / 50000 : ℝ) : ℂ) + ((99223 / 100000 : ℝ) : ℂ) * I))‖ ≤ (2987 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((3 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((14 / 5 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cis5_5_9 cis5_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-5101 / 25000 : ℝ) : ℂ) + ((97801 / 100000 : ℝ) : ℂ) * I)) * ((((47427 / 50000 : ℝ) : ℂ) + ((-7909 / 25000 : ℝ) : ℂ) * I)) - ((((5793 / 50000 : ℝ) : ℂ) + ((99223 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_5_11 :
    ‖Complex.exp (-((16 / 5 : ℝ) * Real.log 5 : ℝ) * I) - ((((2119 / 5000 : ℝ) : ℂ) + ((22613 / 25000 : ℝ) : ℂ) * I))‖ ≤ (653 / 200000 : ℝ) := by
  have hexp : Complex.exp (-((16 / 5 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((3 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis5_5_10 cis5_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((5793 / 50000 : ℝ) : ℂ) + ((99223 / 100000 : ℝ) : ℂ) * I)) * ((((47427 / 50000 : ℝ) : ℂ) + ((-7909 / 25000 : ℝ) : ℂ) * I)) - ((((2119 / 5000 : ℝ) : ℂ) + ((22613 / 25000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_5_12 :
    ‖Complex.exp (-((17 / 5 : ℝ) * Real.log 5 : ℝ) * I) - ((((13763 / 20000 : ℝ) : ℂ) + ((7239 / 10000 : ℝ) : ℂ) * I))‖ ≤ (443 / 125000 : ℝ) := by
  have hexp : Complex.exp (-((17 / 5 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((16 / 5 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cis5_5_11 cis5_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((2119 / 5000 : ℝ) : ℂ) + ((22613 / 25000 : ℝ) : ℂ) * I)) * ((((47427 / 50000 : ℝ) : ℂ) + ((-7909 / 25000 : ℝ) : ℂ) * I)) - ((((13763 / 20000 : ℝ) : ℂ) + ((7239 / 10000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_5_13 :
    ‖Complex.exp (-((18 / 5 : ℝ) * Real.log 5 : ℝ) * I) - ((((3527 / 4000 : ℝ) : ℂ) + ((23447 / 50000 : ℝ) : ℂ) * I))‖ ≤ (239 / 62500 : ℝ) := by
  have hexp : Complex.exp (-((18 / 5 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((17 / 5 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis5_5_12 cis5_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((13763 / 20000 : ℝ) : ℂ) + ((7239 / 10000 : ℝ) : ℂ) * I)) * ((((47427 / 50000 : ℝ) : ℂ) + ((-7909 / 25000 : ℝ) : ℂ) * I)) - ((((3527 / 4000 : ℝ) : ℂ) + ((23447 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_5_14 :
    ‖Complex.exp (-((19 / 5 : ℝ) * Real.log 5 : ℝ) * I) - ((((98473 / 100000 : ℝ) : ℂ) + ((8293 / 50000 : ℝ) : ℂ) * I))‖ ≤ (2051 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((19 / 5 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((18 / 5 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis5_5_13 cis5_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((3527 / 4000 : ℝ) : ℂ) + ((23447 / 50000 : ℝ) : ℂ) * I)) * ((((47427 / 50000 : ℝ) : ℂ) + ((-7909 / 25000 : ℝ) : ℂ) * I)) - ((((98473 / 100000 : ℝ) : ℂ) + ((8293 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_5_15 :
    ‖Complex.exp (-((4 : ℝ) * Real.log 5 : ℝ) * I) - ((((98653 / 100000 : ℝ) : ℂ) + ((-771 / 5000 : ℝ) : ℂ) * I))‖ ≤ (137 / 31250 : ℝ) := by
  have hexp : Complex.exp (-((4 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((19 / 5 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 125000 : ℝ)) cis5_5_14 cis5_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((98473 / 100000 : ℝ) : ℂ) + ((8293 / 50000 : ℝ) : ℂ) * I)) * ((((47427 / 50000 : ℝ) : ℂ) + ((-7909 / 25000 : ℝ) : ℂ) * I)) - ((((98653 / 100000 : ℝ) : ℂ) + ((-771 / 5000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_5_16 :
    ‖Complex.exp (-((21 / 5 : ℝ) * Real.log 5 : ℝ) * I) - ((((44349 / 50000 : ℝ) : ℂ) + ((-11459 / 25000 : ℝ) : ℂ) * I))‖ ≤ (2331 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((21 / 5 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((4 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis5_5_15 cis5_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((98653 / 100000 : ℝ) : ℂ) + ((-771 / 5000 : ℝ) : ℂ) * I)) * ((((47427 / 50000 : ℝ) : ℂ) + ((-7909 / 25000 : ℝ) : ℂ) * I)) - ((((44349 / 50000 : ℝ) : ℂ) + ((-11459 / 25000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_5_17 :
    ‖Complex.exp (-((22 / 5 : ℝ) * Real.log 5 : ℝ) * I) - ((((69633 / 100000 : ℝ) : ℂ) + ((-35769 / 50000 : ℝ) : ℂ) * I))‖ ≤ (4939 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((22 / 5 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((21 / 5 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 1000000 : ℝ)) cis5_5_16 cis5_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((44349 / 50000 : ℝ) : ℂ) + ((-11459 / 25000 : ℝ) : ℂ) * I)) * ((((47427 / 50000 : ℝ) : ℂ) + ((-7909 / 25000 : ℝ) : ℂ) * I)) - ((((69633 / 100000 : ℝ) : ℂ) + ((-35769 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_5_18 :
    ‖Complex.exp (-((23 / 5 : ℝ) * Real.log 5 : ℝ) * I) - ((((21709 / 50000 : ℝ) : ℂ) + ((-44943 / 50000 : ℝ) : ℂ) * I))‖ ≤ (5217 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((23 / 5 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((22 / 5 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis5_5_17 cis5_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((69633 / 100000 : ℝ) : ℂ) + ((-35769 / 50000 : ℝ) : ℂ) * I)) * ((((47427 / 50000 : ℝ) : ℂ) + ((-7909 / 25000 : ℝ) : ℂ) * I)) - ((((21709 / 50000 : ℝ) : ℂ) + ((-44943 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_5_19 :
    ‖Complex.exp (-((24 / 5 : ℝ) * Real.log 5 : ℝ) * I) - ((((12747 / 100000 : ℝ) : ℂ) + ((-24749 / 25000 : ℝ) : ℂ) * I))‖ ≤ (5497 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((24 / 5 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((23 / 5 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis5_5_18 cis5_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((21709 / 50000 : ℝ) : ℂ) + ((-44943 / 50000 : ℝ) : ℂ) * I)) * ((((47427 / 50000 : ℝ) : ℂ) + ((-7909 / 25000 : ℝ) : ℂ) * I)) - ((((12747 / 100000 : ℝ) : ℂ) + ((-24749 / 25000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_5_20 :
    ‖Complex.exp (-((5 : ℝ) * Real.log 5 : ℝ) * I) - ((((-19227 / 100000 : ℝ) : ℂ) + ((-48967 / 50000 : ℝ) : ℂ) * I))‖ ≤ (2889 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((5 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((24 / 5 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis5_5_19 cis5_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((12747 / 100000 : ℝ) : ℂ) + ((-24749 / 25000 : ℝ) : ℂ) * I)) * ((((47427 / 50000 : ℝ) : ℂ) + ((-7909 / 25000 : ℝ) : ℂ) * I)) - ((((-19227 / 100000 : ℝ) : ℂ) + ((-48967 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_5_21 :
    ‖Complex.exp (-((26 / 5 : ℝ) * Real.log 5 : ℝ) * I) - ((((-2461 / 5000 : ℝ) : ℂ) + ((-21703 / 25000 : ℝ) : ℂ) * I))‖ ≤ (757 / 125000 : ℝ) := by
  have hexp : Complex.exp (-((26 / 5 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((5 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis5_5_20 cis5_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-19227 / 100000 : ℝ) : ℂ) + ((-48967 / 50000 : ℝ) : ℂ) * I)) * ((((47427 / 50000 : ℝ) : ℂ) + ((-7909 / 25000 : ℝ) : ℂ) * I)) - ((((-2461 / 5000 : ℝ) : ℂ) + ((-21703 / 25000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_5_22 :
    ‖Complex.exp (-((27 / 5 : ℝ) * Real.log 5 : ℝ) * I) - ((((-74151 / 100000 : ℝ) : ℂ) + ((-66773 / 100000 : ℝ) : ℂ) * I))‖ ≤ (1267 / 200000 : ℝ) := by
  have hexp : Complex.exp (-((27 / 5 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((26 / 5 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cis5_5_21 cis5_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-2461 / 5000 : ℝ) : ℂ) + ((-21703 / 25000 : ℝ) : ℂ) * I)) * ((((47427 / 50000 : ℝ) : ℂ) + ((-7909 / 25000 : ℝ) : ℂ) * I)) - ((((-74151 / 100000 : ℝ) : ℂ) + ((-66773 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_5_23 :
    ‖Complex.exp (-((28 / 5 : ℝ) * Real.log 5 : ℝ) * I) - ((((-91459 / 100000 : ℝ) : ℂ) + ((-19939 / 50000 : ℝ) : ℂ) * I))‖ ≤ (6619 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((28 / 5 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((27 / 5 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 100000 : ℝ)) cis5_5_22 cis5_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-74151 / 100000 : ℝ) : ℂ) + ((-66773 / 100000 : ℝ) : ℂ) * I)) * ((((47427 / 50000 : ℝ) : ℂ) + ((-7909 / 25000 : ℝ) : ℂ) * I)) - ((((-91459 / 100000 : ℝ) : ℂ) + ((-19939 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma pt3_0 (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (0 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (0 : ℕ) * (1 / 5 : ℝ) : ℝ) = (1 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (0 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((1 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod3_grid_point_step χ hχ (by norm_num) cis2_2_0 cis4_4_0 cis5_5_0
    (B := (2997 / 5000 : ℝ)) (a4 := (1007 / 1000 : ℝ)) (a5 := (517 / 400 : ℝ)) (p4b := (3951 / 200 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
  · refine norm_ge_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num

private lemma pt3_1 (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (1 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (1 : ℕ) * (1 / 5 : ℝ) : ℝ) = (6 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (1 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((6 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod3_grid_point_step χ hχ (by norm_num) cis2_2_1 cis4_4_1 cis5_5_1
    (B := (3241 / 5000 : ℝ)) (a4 := (8859 / 10000 : ℝ)) (a5 := (2251 / 2000 : ℝ)) (p4b := (25623 / 1000 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
  · refine norm_ge_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num

private lemma pt3_2 (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (2 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (2 : ℕ) * (1 / 5 : ℝ) : ℝ) = (7 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (2 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((7 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod3_grid_point_step χ hχ (by norm_num) cis2_2_2 cis4_4_2 cis5_5_2
    (B := (3519 / 5000 : ℝ)) (a4 := (3977 / 5000 : ℝ)) (a5 := (2497 / 2500 : ℝ)) (p4b := (32947 / 1000 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
  · refine norm_ge_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num

private lemma pt3_3 (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (3 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (3 : ℕ) * (1 / 5 : ℝ) : ℝ) = (8 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (3 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((8 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod3_grid_point_step χ hχ (by norm_num) cis2_2_3 cis4_4_3 cis5_5_3
    (B := (7657 / 10000 : ℝ)) (a4 := (7269 / 10000 : ℝ)) (a5 := (563 / 625 : ℝ)) (p4b := (8399 / 200 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
  · refine norm_ge_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num

private lemma pt3_4 (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (4 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (4 : ℕ) * (1 / 5 : ℝ) : ℝ) = (9 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (4 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((9 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod3_grid_point_step χ hχ (by norm_num) cis2_2_4 cis4_4_4 cis5_5_4
    (B := (1667 / 2000 : ℝ)) (a4 := (843 / 1250 : ℝ)) (a5 := (4119 / 5000 : ℝ)) (p4b := (6634 / 125 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
  · refine norm_ge_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num

private lemma pt3_5 (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (5 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (5 : ℕ) * (1 / 5 : ℝ) : ℝ) = (2 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (5 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((2 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod3_grid_point_step χ hχ (by norm_num) cis2_2_5 cis4_4_5 cis5_5_5
    (B := (1813 / 2000 : ℝ)) (a4 := (317 / 500 : ℝ)) (a5 := (953 / 1250 : ℝ)) (p4b := (16629 / 250 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
  · refine norm_ge_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num

private lemma pt3_6 (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (6 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (6 : ℕ) * (1 / 5 : ℝ) : ℝ) = (11 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (6 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((11 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod3_grid_point_step χ hχ (by norm_num) cis2_2_6 cis4_4_6 cis5_5_6
    (B := (9841 / 10000 : ℝ)) (a4 := (1507 / 2500 : ℝ)) (a5 := (7129 / 10000 : ℝ)) (p4b := (82703 / 1000 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
  · refine norm_ge_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num

private lemma pt3_7 (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (7 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (7 : ℕ) * (1 / 5 : ℝ) : ℝ) = (12 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (7 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((12 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod3_grid_point_step χ hχ (by norm_num) cis2_2_7 cis4_4_7 cis5_5_7
    (B := (5329 / 5000 : ℝ)) (a4 := (1447 / 2500 : ℝ)) (a5 := (6727 / 10000 : ℝ)) (p4b := (102043 / 1000 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
  · refine norm_ge_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num

private lemma pt3_8 (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (8 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (8 : ℕ) * (1 / 5 : ℝ) : ℝ) = (13 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (8 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((13 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod3_grid_point_step χ hχ (by norm_num) cis2_2_8 cis4_4_8 cis5_5_8
    (B := (2877 / 2500 : ℝ)) (a4 := (5607 / 10000 : ℝ)) (a5 := (16 / 25 : ℝ)) (p4b := (15623 / 125 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
  · refine norm_ge_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num

private lemma pt3_9 (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (9 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (9 : ℕ) * (1 / 5 : ℝ) : ℝ) = (14 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (9 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((14 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod3_grid_point_step χ hχ (by norm_num) cis2_2_9 cis4_4_9 cis5_5_9
    (B := (12383 / 10000 : ℝ)) (a4 := (5473 / 10000 : ℝ)) (a5 := (1533 / 2500 : ℝ)) (p4b := (19001 / 125 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
  · refine norm_ge_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num

private lemma pt3_10 (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (10 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (10 : ℕ) * (1 / 5 : ℝ) : ℝ) = (3 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (10 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((3 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod3_grid_point_step χ hχ (by norm_num) cis2_2_10 cis4_4_10 cis5_5_10
    (B := (13273 / 10000 : ℝ)) (a4 := (269 / 500 : ℝ)) (a5 := (5913 / 10000 : ℝ)) (p4b := (91819 / 500 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
  · refine norm_ge_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num

private lemma pt3_11 (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (11 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (11 : ℕ) * (1 / 5 : ℝ) : ℝ) = (16 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (11 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((16 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod3_grid_point_step χ hχ (by norm_num) cis2_2_11 cis4_4_11 cis5_5_11
    (B := (7083 / 5000 : ℝ)) (a4 := (133 / 250 : ℝ)) (a5 := (717 / 1250 : ℝ)) (p4b := (27554 / 125 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
  · refine norm_ge_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num

private lemma pt3_12 (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (12 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (12 : ℕ) * (1 / 5 : ℝ) : ℝ) = (17 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (12 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((17 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod3_grid_point_step χ hχ (by norm_num) cis2_2_12 cis4_4_12 cis5_5_12
    (B := (3763 / 2500 : ℝ)) (a4 := (5289 / 10000 : ℝ)) (a5 := (5593 / 10000 : ℝ)) (p4b := (262987 / 1000 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
  · refine norm_ge_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num

private lemma pt3_13 (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (13 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (13 : ℕ) * (1 / 5 : ℝ) : ℝ) = (18 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (13 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((18 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod3_grid_point_step χ hχ (by norm_num) cis2_2_13 cis4_4_13 cis5_5_13
    (B := (3183 / 2000 : ℝ)) (a4 := (1057 / 2000 : ℝ)) (a5 := (137 / 250 : ℝ)) (p4b := (311937 / 1000 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
  · refine norm_ge_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num

private lemma pt3_14 (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (14 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (14 : ℕ) * (1 / 5 : ℝ) : ℝ) = (19 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (14 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((19 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod3_grid_point_step χ hχ (by norm_num) cis2_2_14 cis4_4_14 cis5_5_14
    (B := (8371 / 5000 : ℝ)) (a4 := (5303 / 10000 : ℝ)) (a5 := (5393 / 10000 : ℝ)) (p4b := (73591 / 200 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
  · refine norm_ge_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num

private lemma pt3_15 (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (15 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (15 : ℕ) * (1 / 5 : ℝ) : ℝ) = (4 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (15 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((4 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod3_grid_point_step χ hχ (by norm_num) cis2_2_15 cis4_4_15 cis5_5_15
    (B := (4379 / 2500 : ℝ)) (a4 := (5341 / 10000 : ℝ)) (a5 := (5329 / 10000 : ℝ)) (p4b := (431751 / 1000 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
  · refine norm_ge_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num

private lemma pt3_16 (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (16 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (16 : ℕ) * (1 / 5 : ℝ) : ℝ) = (21 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (16 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((21 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod3_grid_point_step χ hχ (by norm_num) cis2_2_16 cis4_4_16 cis5_5_16
    (B := (18221 / 10000 : ℝ)) (a4 := (5399 / 10000 : ℝ)) (a5 := (2643 / 5000 : ℝ)) (p4b := (252037 / 500 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
  · refine norm_ge_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num

private lemma pt3_17 (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (17 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (17 : ℕ) * (1 / 5 : ℝ) : ℝ) = (22 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (17 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((22 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod3_grid_point_step χ hχ (by norm_num) cis2_2_17 cis4_4_17 cis5_5_17
    (B := (9419 / 5000 : ℝ)) (a4 := (2737 / 5000 : ℝ)) (a5 := (263 / 500 : ℝ)) (p4b := (585711 / 1000 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
  · refine norm_ge_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num

private lemma pt3_18 (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (18 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (18 : ℕ) * (1 / 5 : ℝ) : ℝ) = (23 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (18 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((23 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod3_grid_point_step χ hχ (by norm_num) cis2_2_18 cis4_4_18 cis5_5_18
    (B := (387 / 200 : ℝ)) (a4 := (1113 / 2000 : ℝ)) (a5 := (5251 / 10000 : ℝ)) (p4b := (677489 / 1000 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
  · refine norm_ge_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num

private lemma pt3_19 (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (19 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (19 : ℕ) * (1 / 5 : ℝ) : ℝ) = (24 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (19 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((24 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod3_grid_point_step χ hχ (by norm_num) cis2_2_19 cis4_4_19 cis5_5_19
    (B := (987 / 500 : ℝ)) (a4 := (709 / 1250 : ℝ)) (a5 := (5257 / 10000 : ℝ)) (p4b := (78027 / 100 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
  · refine norm_ge_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num

private lemma pt3_20 (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (20 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (20 : ℕ) * (1 / 5 : ℝ) : ℝ) = (5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (20 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod3_grid_point_step χ hχ (by norm_num) cis2_2_20 cis4_4_20 cis5_5_20
    (B := (19989 / 10000 : ℝ)) (a4 := (5793 / 10000 : ℝ)) (a5 := (5277 / 10000 : ℝ)) (p4b := (894957 / 1000 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
  · refine norm_ge_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num

private lemma pt3_21 (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (21 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (21 : ℕ) * (1 / 5 : ℝ) : ℝ) = (26 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (21 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((26 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod3_grid_point_step χ hχ (by norm_num) cis2_2_21 cis4_4_21 cis5_5_21
    (B := (20081 / 10000 : ℝ)) (a4 := (741 / 1250 : ℝ)) (a5 := (531 / 1000 : ℝ)) (p4b := (1022491 / 1000 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
  · refine norm_ge_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num

private lemma pt3_22 (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (22 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (22 : ℕ) * (1 / 5 : ℝ) : ℝ) = (27 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (22 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((27 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod3_grid_point_step χ hχ (by norm_num) cis2_2_22 cis4_4_22 cis5_5_22
    (B := (2 : ℝ)) (a4 := (6077 / 10000 : ℝ)) (a5 := (1071 / 2000 : ℝ)) (p4b := (1163851 / 1000 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
  · refine norm_ge_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num

private lemma pt3_23 (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (23 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (23 : ℕ) * (1 / 5 : ℝ) : ℝ) = (28 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (23 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((28 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod3_grid_point_step χ hχ (by norm_num) cis2_2_23 cis4_4_23 cis5_5_23
    (B := (3947 / 2000 : ℝ)) (a4 := (78 / 125 : ℝ)) (a5 := (1353 / 2500 : ℝ)) (p4b := (1320053 / 1000 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
  · refine norm_ge_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num

end LineGrid3Helpers

variable {q : ℕ} [NeZero q] in
theorem solution (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 3) :
    ∀ k : ℕ, 1 + k * (1 / 5 : ℝ) ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ) →
      (1 / 2 : ℝ) ≤
        ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + k * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  subst hq
  intro k hk
  norm_num at hk
  have hpi : 2 * Real.pi * Real.exp 1 < 1708 / 100 := by
    have hp : Real.pi < 3.1416 := Real.pi_lt_d4
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h1 : 2 * Real.pi * Real.exp 1 < 2 * 3.1416 * Real.exp 1 :=
      mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos 1)
    have h2 : 2 * 3.1416 * Real.exp 1 < 2 * 3.1416 * 2.7182818286 :=
      mul_lt_mul_of_pos_left he (by norm_num)
    linarith
  have hk_lt : k < 24 := by
    by_contra hge
    have hk24 : (24 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_not_gt hge
    linarith
  interval_cases k
  · exact pt3_0 χ hχ
  · exact pt3_1 χ hχ
  · exact pt3_2 χ hχ
  · exact pt3_3 χ hχ
  · exact pt3_4 χ hχ
  · exact pt3_5 χ hχ
  · exact pt3_6 χ hχ
  · exact pt3_7 χ hχ
  · exact pt3_8 χ hχ
  · exact pt3_9 χ hχ
  · exact pt3_10 χ hχ
  · exact pt3_11 χ hχ
  · exact pt3_12 χ hχ
  · exact pt3_13 χ hχ
  · exact pt3_14 χ hχ
  · exact pt3_15 χ hχ
  · exact pt3_16 χ hχ
  · exact pt3_17 χ hχ
  · exact pt3_18 χ hχ
  · exact pt3_19 χ hχ
  · exact pt3_20 χ hχ
  · exact pt3_21 χ hχ
  · exact pt3_22 χ hχ
  · exact pt3_23 χ hχ
