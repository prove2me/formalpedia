-- Prove2me | solution 1 for LL_WindowLineGrid1201.line_grid_four
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-04T18:34:46.243354+00:00
-- url     : https://prove2.me/submissions/dc3f0e44-cea2-44ea-b1f4-3d20a92c2095

import Mathlib

open Complex Set

section LineGrid4Helpers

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

private lemma inv_sqrt3_bounds : (577350 / 1000000 : ℝ) ≤ (Real.sqrt 3)⁻¹ ∧ (Real.sqrt 3)⁻¹ ≤ 577351 / 1000000 :=
  inv_sqrt_bounds_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt5_bounds : (447213 / 1000000 : ℝ) ≤ (Real.sqrt 5)⁻¹ ∧ (Real.sqrt 5)⁻¹ ≤ 447214 / 1000000 :=
  inv_sqrt_bounds_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt7_bounds : (377964 / 1000000 : ℝ) ≤ (Real.sqrt 7)⁻¹ ∧ (Real.sqrt 7)⁻¹ ≤ 377965 / 1000000 :=
  inv_sqrt_bounds_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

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

private lemma prim_mod4 (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive) :
    χ 0 = 0 ∧ χ 1 = 1 ∧ χ 2 = 0 ∧ χ 3 = -1 := by
  have h0nu : ¬ IsUnit (0 : ZMod 4) := fun ⟨u, hu⟩ => by
    have h1u : (u : ZMod 4) * ↑u⁻¹ = 1 := Units.mul_inv u
    rw [hu, zero_mul] at h1u; exact absurd h1u (by decide)
  have h0 : χ 0 = 0 := χ.map_nonunit h0nu
  have h1 : χ 1 = 1 := χ.map_one
  have h2nu : ¬ IsUnit (2 : ZMod 4) := fun ⟨u, hu⟩ => by
    have h0' : (u : ZMod 4) * 2 = 0 := by rw [hu]; decide
    have h20 := congrArg (fun z : ZMod 4 => ((u⁻¹ : (ZMod 4)ˣ) : ZMod 4) * z) h0'
    simp only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] at h20
    exact absurd h20 (by decide)
  have h2 : χ 2 = 0 := χ.map_nonunit h2nu
  have hne : χ ≠ 1 := by
    intro h; rw [h] at hχ
    have h1c : (1 : DirichletCharacter ℂ 4).conductor = 1 := DirichletCharacter.conductor_one
    have h4c : (1 : DirichletCharacter ℂ 4).conductor = 4 := hχ
    omega
  have hsq : χ 3 * χ 3 = 1 := by
    rw [← map_mul, show (3 : ZMod 4) * 3 = 1 by decide]; exact h1
  have h3ne : χ 3 ≠ 1 := by
    intro h3; apply hne; ext u
    have hlt : (u : ZMod 4).val < 4 := ZMod.val_lt (u : ZMod 4)
    have hveq : ((u : ZMod 4).val : ZMod 4) = u := ZMod.natCast_zmod_val (u : ZMod 4)
    rw [MulChar.one_apply u.isUnit]
    interval_cases hv : (u : ZMod 4).val
    · exfalso; exact h0nu (by rw [← show ((0 : ℕ) : ZMod 4) = 0 from rfl, hveq]; exact u.isUnit)
    · rw [← hveq]; simp [h1]
    · exfalso; exact h2nu (by rw [← show ((2 : ℕ) : ZMod 4) = 2 from rfl, hveq]; exact u.isUnit)
    · rw [← hveq]; simp [h3]
  have h3 : χ 3 = -1 := by
    have : (χ 3 - 1) * (χ 3 + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) h3ne
    · linear_combination h
  exact ⟨h0, h1, h2, h3⟩

private lemma LFunction_mod4_em4 (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive)
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    ‖DirichletCharacter.LFunction χ s -
      (1 - (3 : ℂ) ^ (-s) + em4Aq 4 5 s * (5 : ℂ) ^ (-s) - em4Aq 4 7 s * (7 : ℂ) ^ (-s))‖ ≤
      ‖s * (s + 1) * (s + 2) * (s + 3)‖ * (4 : ℝ) ^ (-s.re) *
        ((1 + 1 / 4 : ℝ) ^ (-s.re - 3) + (1 + 3 / 4 : ℝ) ^ (-s.re - 3)) / (720 * (s.re + 3)) := by
  have hp := prim_mod4 χ hχ
  have hL : DirichletCharacter.LFunction χ s =
      (4 : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc (1 : ℕ) 4, χ (a : ZMod 4) *
        HurwitzZeta.hurwitzZeta (((a : ℝ) / (4 : ℝ) : ℝ) : UnitAddCircle) s := by
    rw [DirichletCharacter.LFunction, ZMod.LFunction]
    congr 1; rw [zmod_Icc_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [toAddCircle_of_Icc ha]; push_cast; rfl
  have hexp : ∑ a ∈ Finset.Icc (1 : ℕ) 4, χ (a : ZMod 4) *
      HurwitzZeta.hurwitzZeta (((a : ℝ) / (4 : ℝ) : ℝ) : UnitAddCircle) s =
      HurwitzZeta.hurwitzZeta (((1 : ℝ) / (4 : ℝ) : ℝ) : UnitAddCircle) s -
      HurwitzZeta.hurwitzZeta (((3 : ℝ) / (4 : ℝ) : ℝ) : UnitAddCircle) s := by
    rw [show Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    have h4z : ((4 : ℕ) : ZMod 4) = 0 := by decide
    rw [show ((1 : ℕ) : ZMod 4) = 1 from rfl, show ((2 : ℕ) : ZMod 4) = 2 from rfl,
      show ((3 : ℕ) : ZMod 4) = 3 from rfl, h4z, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
    push_cast; ring
  have he1 := hurwitzZeta_em4_eq (α := 1 / 4) (by norm_num) (by norm_num) hs0 hs1
  have he3 := hurwitzZeta_em4_eq (α := 3 / 4) (by norm_num) (by norm_num) hs0 hs1
  have qt1 := q_mul_em4HzMain (q := 4) (x := 1) (by norm_num) (by norm_num) s
  have qt3 := q_mul_em4HzMain (q := 4) (x := 3) (by norm_num) (by norm_num) s
  norm_num at qt1 qt3
  have hdiff : DirichletCharacter.LFunction χ s -
      (1 - (3 : ℂ) ^ (-s) + em4Aq 4 5 s * (5 : ℂ) ^ (-s) - em4Aq 4 7 s * (7 : ℂ) ^ (-s)) =
      -(s * (s + 1) * (s + 2) * (s + 3)) * ((4 : ℂ) ^ (-s) * (em4Sum (1 / 4) s - em4Sum (3 / 4) s)) := by
    rw [hL, hexp, he1, he3]
    calc (4 : ℂ) ^ (-s) *
          ((em4HzMain (1 / 4) s - s * (s + 1) * (s + 2) * (s + 3) * em4Sum (1 / 4) s) -
           (em4HzMain (3 / 4) s - s * (s + 1) * (s + 2) * (s + 3) * em4Sum (3 / 4) s)) -
          (1 - (3 : ℂ) ^ (-s) + em4Aq 4 5 s * (5 : ℂ) ^ (-s) - em4Aq 4 7 s * (7 : ℂ) ^ (-s))
        = ((4 : ℂ) ^ (-s) * em4HzMain (1 / 4) s - (4 : ℂ) ^ (-s) * em4HzMain (3 / 4) s) -
            (1 - (3 : ℂ) ^ (-s) + em4Aq 4 5 s * (5 : ℂ) ^ (-s) - em4Aq 4 7 s * (7 : ℂ) ^ (-s)) -
            s * (s + 1) * (s + 2) * (s + 3) * ((4 : ℂ) ^ (-s) * (em4Sum (1 / 4) s - em4Sum (3 / 4) s)) := by ring
      _ = _ := by rw [qt1, qt3]; simp; ring
  rw [hdiff, norm_mul (-(s * (s + 1) * (s + 2) * (s + 3))), norm_neg, norm_mul ((4 : ℂ) ^ (-s))]
  have h4n : ‖(4 : ℂ) ^ (-s)‖ = (4 : ℝ) ^ (-s.re) := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.neg_re]
  rw [h4n]
  have hs1n := em4Sum_norm_le (α := 1 / 4) (by norm_num) hs0
  have hs3n := em4Sum_norm_le (α := 3 / 4) (by norm_num) hs0
  have hsum : ‖em4Sum (1 / 4) s - em4Sum (3 / 4) s‖ ≤
      ((1 + 1 / 4 : ℝ) ^ (-s.re - 3) + (1 + 3 / 4 : ℝ) ^ (-s.re - 3)) / (720 * (s.re + 3)) := by
    have htri := norm_sub_le (em4Sum (1 / 4) s) (em4Sum (3 / 4) s)
    rw [add_div]
    linarith
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (-s.re)))
    (norm_nonneg (s * (s + 1) * (s + 2) * (s + 3)))
  refine hmul.trans_eq ?_
  ring

private lemma mod4_grid_point_step (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive)
    {t : ℝ} (ht : 1 ≤ t)
    {u3 u5 u7 : ℂ} {e3 e5 e7 : ℝ}
    (hu3 : ‖Complex.exp (-((t * Real.log 3 : ℝ) : ℂ) * I) - u3‖ ≤ e3)
    (hu5 : ‖Complex.exp (-((t * Real.log 5 : ℝ) : ℂ) * I) - u5‖ ≤ e5)
    (hu7 : ‖Complex.exp (-((t * Real.log 7 : ℝ) : ℂ) * I) - u7‖ ≤ e7)
    {B a5 a7 p4b : ℝ}
    (ha5 : ‖em4Aq 4 5 (1 / 2 + (t : ℂ) * I)‖ ≤ a5)
    (ha7 : ‖em4Aq 4 7 (1 / 2 + (t : ℂ) * I)‖ ≤ a7)
    (hp4b : ‖(1 / 2 + (t : ℂ) * I) * (1 / 2 + (t : ℂ) * I + 1) *
      (1 / 2 + (t : ℂ) * I + 2) * (1 / 2 + (t : ℂ) * I + 3)‖ ≤ p4b)
    (hm : B ≤ ‖1 - (5773505 / 10000000 : ℝ) * u3 +
      em4Aq 4 5 (1 / 2 + (t : ℂ) * I) * ((4472135 / 10000000 : ℝ) * u5) -
      em4Aq 4 7 (1 / 2 + (t : ℂ) * I) * ((3779645 / 10000000 : ℝ) * u7)‖)
    (hmargin : 1 / 2 + (5 / 10000000 + 577351 / 1000000 * e3) +
      a5 * (5 / 10000000 + 447214 / 1000000 * e5) +
      a7 * (5 / 10000000 + 377965 / 1000000 * e7) +
      p4b * (1 / 2 * ((64 / 125 : ℝ) + 64 / 343) / 2520) ≤ B) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + (t : ℂ) * I)‖ := by
  set s : ℂ := 1 / 2 + (t : ℂ) * I
  have hs0 : 0 < s.re := by simp [s]
  have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.im h; simp [s] at this; linarith
  have hsre : s.re = 1 / 2 := by simp [s]
  have hlem := LFunction_mod4_em4 χ hχ hs0 hs1
  rw [hsre] at hlem
  have h4h : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hp5 : (1 + 1 / 4 : ℝ) ^ (-(1 / 2 : ℝ) - 3) ≤ 64 / 125 := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 1 + 1 / 4) (by norm_num : -(1 / 2 : ℝ) - 3 ≤ -3)
    have h2 : (1 + 1 / 4 : ℝ) ^ (-3 : ℝ) = 64 / 125 := by rw [Real.rpow_neg (by norm_num)]; norm_num
    linarith
  have hp7 : (1 + 3 / 4 : ℝ) ^ (-(1 / 2 : ℝ) - 3) ≤ 64 / 343 := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 1 + 3 / 4) (by norm_num : -(1 / 2 : ℝ) - 3 ≤ -3)
    have h2 : (1 + 3 / 4 : ℝ) ^ (-3 : ℝ) = 64 / 343 := by rw [Real.rpow_neg (by norm_num)]; norm_num
    linarith
  have hrem_le : ‖s * (s + 1) * (s + 2) * (s + 3)‖ * (4 : ℝ) ^ (-(1 / 2 : ℝ)) *
      ((1 + 1 / 4 : ℝ) ^ (-(1 / 2 : ℝ) - 3) + (1 + 3 / 4 : ℝ) ^ (-(1 / 2 : ℝ) - 3)) / (720 * (1 / 2 + 3)) ≤
      p4b * (1 / 2 * ((64 / 125 : ℝ) + 64 / 343) / 2520) := by
    rw [h4h, show (720 : ℝ) * (1 / 2 + 3) = 2520 by norm_num]
    have h1 : ‖s * (s + 1) * (s + 2) * (s + 3)‖ * (1 / 2) *
        ((1 + 1 / 4 : ℝ) ^ (-(1 / 2 : ℝ) - 3) + (1 + 3 / 4 : ℝ) ^ (-(1 / 2 : ℝ) - 3)) ≤
        p4b * ((1 / 2 : ℝ) * ((64 / 125 : ℝ) + 64 / 343)) := by
      have hm1 := mul_le_mul_of_nonneg_right hp4b (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hm2 := mul_le_mul hm1 (add_le_add hp5 hp7) (by positivity) (by
        have : 0 ≤ p4b := le_trans (norm_nonneg _) hp4b; linarith)
      linarith
    exact (div_le_div_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 2520)).trans_eq (by ring)
  have herr_pow : ∀ {x : ℝ} {r r' rb : ℝ} {u u' : ℂ} {er : ℝ},
      0 < x → r = (Real.sqrt x)⁻¹ → |r - r'| ≤ 5 / 10000000 → 0 ≤ r' → r' ≤ rb →
      u = Complex.exp (-((t * Real.log x : ℝ) : ℂ) * I) → ‖u - u'‖ ≤ er →
      ‖(x : ℂ) ^ (-s) - (r' : ℂ) * u'‖ ≤ 5 / 10000000 + rb * er := by
    intro x r r' rb u u' er hx hr hrr hr'0 hr'b hu huu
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
      _ ≤ 5 / 10000000 + rb * er := by
          have := mul_le_mul hr'b huu (norm_nonneg _) (le_trans hr'0 hr'b)
          linarith
  have he3' : ‖(3 : ℂ) ^ (-s) - (5773505 / 10000000 : ℝ) * u3‖ ≤ 5 / 10000000 + 577351 / 1000000 * e3 :=
    herr_pow (x := 3) (r := (Real.sqrt 3)⁻¹) (r' := 5773505 / 10000000) (rb := 577351 / 1000000)
      (er := e3) (by norm_num) rfl
      (abs_le.mpr ⟨by linarith [inv_sqrt3_bounds.1], by linarith [inv_sqrt3_bounds.2]⟩)
      (by norm_num) (by norm_num) rfl hu3
  have he5' : ‖(5 : ℂ) ^ (-s) - (4472135 / 10000000 : ℝ) * u5‖ ≤ 5 / 10000000 + 447214 / 1000000 * e5 :=
    herr_pow (x := 5) (r := (Real.sqrt 5)⁻¹) (r' := 4472135 / 10000000) (rb := 447214 / 1000000)
      (er := e5) (by norm_num) rfl
      (abs_le.mpr ⟨by linarith [inv_sqrt5_bounds.1], by linarith [inv_sqrt5_bounds.2]⟩)
      (by norm_num) (by norm_num) rfl hu5
  have he7' : ‖(7 : ℂ) ^ (-s) - (3779645 / 10000000 : ℝ) * u7‖ ≤ 5 / 10000000 + 377965 / 1000000 * e7 :=
    herr_pow (x := 7) (r := (Real.sqrt 7)⁻¹) (r' := 3779645 / 10000000) (rb := 377965 / 1000000)
      (er := e7) (by norm_num) rfl
      (abs_le.mpr ⟨by linarith [inv_sqrt7_bounds.1], by linarith [inv_sqrt7_bounds.2]⟩)
      (by norm_num) (by norm_num) rfl hu7
  set M_exact := 1 - (3 : ℂ) ^ (-s) + em4Aq 4 5 s * (5 : ℂ) ^ (-s) - em4Aq 4 7 s * (7 : ℂ) ^ (-s)
  set M_app := 1 - (5773505 / 10000000 : ℝ) * u3 +
    em4Aq 4 5 s * ((4472135 / 10000000 : ℝ) * u5) - em4Aq 4 7 s * ((3779645 / 10000000 : ℝ) * u7)
  have hMdiff : ‖M_exact - M_app‖ ≤ (5 / 10000000 + 577351 / 1000000 * e3) +
      a5 * (5 / 10000000 + 447214 / 1000000 * e5) +
      a7 * (5 / 10000000 + 377965 / 1000000 * e7) := by
    have hid : M_exact - M_app = -((3 : ℂ) ^ (-s) - (5773505 / 10000000 : ℝ) * u3) +
        (em4Aq 4 5 s * ((5 : ℂ) ^ (-s) - (4472135 / 10000000 : ℝ) * u5) -
         em4Aq 4 7 s * ((7 : ℂ) ^ (-s) - (3779645 / 10000000 : ℝ) * u7)) := by
      dsimp [M_exact, M_app]; ring
    rw [hid]
    have t1 := norm_add_le (-((3 : ℂ) ^ (-s) - (5773505 / 10000000 : ℝ) * u3))
      (em4Aq 4 5 s * ((5 : ℂ) ^ (-s) - (4472135 / 10000000 : ℝ) * u5) -
       em4Aq 4 7 s * ((7 : ℂ) ^ (-s) - (3779645 / 10000000 : ℝ) * u7))
    have t2 := norm_sub_le (em4Aq 4 5 s * ((5 : ℂ) ^ (-s) - (4472135 / 10000000 : ℝ) * u5))
      (em4Aq 4 7 s * ((7 : ℂ) ^ (-s) - (3779645 / 10000000 : ℝ) * u7))
    rw [norm_neg] at t1
    rw [norm_mul, norm_mul] at t2
    have m5 := mul_le_mul ha5 he5' (norm_nonneg _) (le_trans (norm_nonneg _) ha5)
    have m7 := mul_le_mul ha7 he7' (norm_nonneg _) (le_trans (norm_nonneg _) ha7)
    linarith
  have hrev1 := norm_sub_norm_le M_app M_exact
  have hrev2 := norm_sub_norm_le M_exact (DirichletCharacter.LFunction χ s)
  rw [norm_sub_rev M_app M_exact] at hrev1
  rw [norm_sub_rev M_exact (DirichletCharacter.LFunction χ s)] at hrev2
  linarith


private lemma cis3_3_0 :
    ‖Complex.exp ((-((1 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) - ((((1137 / 2500 : ℝ) : ℂ) + ((-89057 / 100000 : ℝ) : ℂ) * I))‖ ≤ (133 / 500000 : ℝ) := by
  have hlog := log3_bounds
  have hd : |((1 : ℝ) * Real.log 3) / 16 - (3433 / 50000 : ℝ)| ≤ (17 / 5000000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (3433 / 50000 : ℝ)) (c0 := (24941 / 25000 : ℝ)) (s0 := (-6861 / 100000 : ℝ))
    (c1 := (49529 / 50000 : ℝ)) (s1 := (-1369 / 10000 : ℝ)) (c2 := (96251 / 100000 : ℝ)) (s2 := (-13561 / 50000 : ℝ))
    (c3 := (85287 / 100000 : ℝ)) (s3 := (-5221 / 10000 : ℝ)) (c4 := (1137 / 2500 : ℝ)) (s4 := (-89057 / 100000 : ℝ))
    (ε0 := (23 / 2000000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis3_3_step :
    ‖Complex.exp ((-((1 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) - ((((24397 / 25000 : ℝ) : ℂ) + ((-21793 / 100000 : ℝ) : ℂ) * I))‖ ≤ (13 / 62500 : ℝ) := by
  have hlog := log3_bounds
  have hd : |((1 / 5 : ℝ) * Real.log 3) / 16 - (1373 / 100000 : ℝ)| ≤ (27 / 10000000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (1373 / 100000 : ℝ)) (c0 := (9999 / 10000 : ℝ)) (s0 := (-1373 / 100000 : ℝ))
    (c1 := (99961 / 100000 : ℝ)) (s1 := (-1373 / 50000 : ℝ)) (c2 := (99847 / 100000 : ℝ)) (s2 := (-549 / 10000 : ℝ))
    (c3 := (99393 / 100000 : ℝ)) (s3 := (-10963 / 100000 : ℝ)) (c4 := (24397 / 25000 : ℝ)) (s4 := (-21793 / 100000 : ℝ))
    (ε0 := (89 / 10000000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis3_3_1 :
    ‖Complex.exp ((-((6 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) - ((((999 / 4000 : ℝ) : ℂ) + ((-4841 / 5000 : ℝ) : ℂ) * I))‖ ≤ (3 / 6250 : ℝ) := by
  have hexp : Complex.exp ((-((6 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) =
      Complex.exp ((-((1 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis3_3_0 cis3_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((1137 / 2500 : ℝ) : ℂ) + ((-89057 / 100000 : ℝ) : ℂ) * I)) * ((((24397 / 25000 : ℝ) : ℂ) + ((-21793 / 100000 : ℝ) : ℂ) * I)) - ((((999 / 4000 : ℝ) : ℂ) + ((-4841 / 5000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis3_3_2 :
    ‖Complex.exp ((-((7 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) - ((((3273 / 100000 : ℝ) : ℂ) + ((-12491 / 12500 : ℝ) : ℂ) * I))‖ ≤ (697 / 1000000 : ℝ) := by
  have hexp : Complex.exp ((-((7 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) =
      Complex.exp ((-((6 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (9 / 1000000 : ℝ)) cis3_3_1 cis3_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((999 / 4000 : ℝ) : ℂ) + ((-4841 / 5000 : ℝ) : ℂ) * I)) * ((((24397 / 25000 : ℝ) : ℂ) + ((-21793 / 100000 : ℝ) : ℂ) * I)) - ((((3273 / 100000 : ℝ) : ℂ) + ((-12491 / 12500 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis3_3_3 :
    ‖Complex.exp ((-((8 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) - ((((-18583 / 100000 : ℝ) : ℂ) + ((-98231 / 100000 : ℝ) : ℂ) * I))‖ ≤ (227 / 250000 : ℝ) := by
  have hexp : Complex.exp ((-((8 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) =
      Complex.exp ((-((7 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 1000000 : ℝ)) cis3_3_2 cis3_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((3273 / 100000 : ℝ) : ℂ) + ((-12491 / 12500 : ℝ) : ℂ) * I)) * ((((24397 / 25000 : ℝ) : ℂ) + ((-21793 / 100000 : ℝ) : ℂ) * I)) - ((((-18583 / 100000 : ℝ) : ℂ) + ((-98231 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis3_3_4 :
    ‖Complex.exp ((-((9 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) - ((((-19771 / 50000 : ℝ) : ℂ) + ((-22953 / 25000 : ℝ) : ℂ) * I))‖ ≤ (7 / 6250 : ℝ) := by
  have hexp : Complex.exp ((-((9 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) =
      Complex.exp ((-((8 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis3_3_3 cis3_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-18583 / 100000 : ℝ) : ℂ) + ((-98231 / 100000 : ℝ) : ℂ) * I)) * ((((24397 / 25000 : ℝ) : ℂ) + ((-21793 / 100000 : ℝ) : ℂ) * I)) - ((((-19771 / 50000 : ℝ) : ℂ) + ((-22953 / 25000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis3_3_5 :
    ‖Complex.exp ((-((2 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) - ((((-58597 / 100000 : ℝ) : ℂ) + ((-4049 / 5000 : ℝ) : ℂ) * I))‖ ≤ (1331 / 1000000 : ℝ) := by
  have hexp : Complex.exp ((-((2 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) =
      Complex.exp ((-((9 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 1000000 : ℝ)) cis3_3_4 cis3_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-19771 / 50000 : ℝ) : ℂ) + ((-22953 / 25000 : ℝ) : ℂ) * I)) * ((((24397 / 25000 : ℝ) : ℂ) + ((-21793 / 100000 : ℝ) : ℂ) * I)) - ((((-58597 / 100000 : ℝ) : ℂ) + ((-4049 / 5000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis3_3_6 :
    ‖Complex.exp ((-((11 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) - ((((-4677 / 6250 : ℝ) : ℂ) + ((-66257 / 100000 : ℝ) : ℂ) * I))‖ ≤ (773 / 500000 : ℝ) := by
  have hexp : Complex.exp ((-((11 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) =
      Complex.exp ((-((2 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis3_3_5 cis3_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-58597 / 100000 : ℝ) : ℂ) + ((-4049 / 5000 : ℝ) : ℂ) * I)) * ((((24397 / 25000 : ℝ) : ℂ) + ((-21793 / 100000 : ℝ) : ℂ) * I)) - ((((-4677 / 6250 : ℝ) : ℂ) + ((-66257 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis3_3_7 :
    ‖Complex.exp ((-((12 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) - ((((-43733 / 50000 : ℝ) : ℂ) + ((-48351 / 100000 : ℝ) : ℂ) * I))‖ ≤ (1761 / 1000000 : ℝ) := by
  have hexp : Complex.exp ((-((12 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) =
      Complex.exp ((-((11 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis3_3_6 cis3_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-4677 / 6250 : ℝ) : ℂ) + ((-66257 / 100000 : ℝ) : ℂ) * I)) * ((((24397 / 25000 : ℝ) : ℂ) + ((-21793 / 100000 : ℝ) : ℂ) * I)) - ((((-43733 / 50000 : ℝ) : ℂ) + ((-48351 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis3_3_8 :
    ‖Complex.exp ((-((13 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) - ((((-95893 / 100000 : ℝ) : ℂ) + ((-28123 / 100000 : ℝ) : ℂ) * I))‖ ≤ (1977 / 1000000 : ℝ) := by
  have hexp : Complex.exp ((-((13 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) =
      Complex.exp ((-((12 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 125000 : ℝ)) cis3_3_7 cis3_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-43733 / 50000 : ℝ) : ℂ) + ((-48351 / 100000 : ℝ) : ℂ) * I)) * ((((24397 / 25000 : ℝ) : ℂ) + ((-21793 / 100000 : ℝ) : ℂ) * I)) - ((((-95893 / 100000 : ℝ) : ℂ) + ((-28123 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis3_3_9 :
    ‖Complex.exp ((-((14 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) - ((((-99709 / 100000 : ℝ) : ℂ) + ((-6547 / 100000 : ℝ) : ℂ) * I))‖ ≤ (2189 / 1000000 : ℝ) := by
  have hexp : Complex.exp ((-((14 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) =
      Complex.exp ((-((13 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis3_3_8 cis3_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-95893 / 100000 : ℝ) : ℂ) + ((-28123 / 100000 : ℝ) : ℂ) * I)) * ((((24397 / 25000 : ℝ) : ℂ) + ((-21793 / 100000 : ℝ) : ℂ) * I)) - ((((-99709 / 100000 : ℝ) : ℂ) + ((-6547 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis3_3_10 :
    ‖Complex.exp ((-((3 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) - ((((-98731 / 100000 : ℝ) : ℂ) + ((767 / 5000 : ℝ) : ℂ) * I))‖ ≤ (601 / 250000 : ℝ) := by
  have hexp : Complex.exp ((-((3 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) =
      Complex.exp ((-((14 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis3_3_9 cis3_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-99709 / 100000 : ℝ) : ℂ) + ((-6547 / 100000 : ℝ) : ℂ) * I)) * ((((24397 / 25000 : ℝ) : ℂ) + ((-21793 / 100000 : ℝ) : ℂ) * I)) - ((((-98731 / 100000 : ℝ) : ℂ) + ((767 / 5000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis3_3_11 :
    ‖Complex.exp ((-((16 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) - ((((-93007 / 100000 : ℝ) : ℂ) + ((18243 / 50000 : ℝ) : ℂ) * I))‖ ≤ (2621 / 1000000 : ℝ) := by
  have hexp : Complex.exp ((-((16 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) =
      Complex.exp ((-((3 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (9 / 1000000 : ℝ)) cis3_3_10 cis3_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-98731 / 100000 : ℝ) : ℂ) + ((767 / 5000 : ℝ) : ℂ) * I)) * ((((24397 / 25000 : ℝ) : ℂ) + ((-21793 / 100000 : ℝ) : ℂ) * I)) - ((((-93007 / 100000 : ℝ) : ℂ) + ((18243 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis3_3_12 :
    ‖Complex.exp ((-((17 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) - ((((-20703 / 25000 : ℝ) : ℂ) + ((447 / 800 : ℝ) : ℂ) * I))‖ ≤ (2833 / 1000000 : ℝ) := by
  have hexp : Complex.exp ((-((17 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) =
      Complex.exp ((-((16 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis3_3_11 cis3_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-93007 / 100000 : ℝ) : ℂ) + ((18243 / 50000 : ℝ) : ℂ) * I)) * ((((24397 / 25000 : ℝ) : ℂ) + ((-21793 / 100000 : ℝ) : ℂ) * I)) - ((((-20703 / 25000 : ℝ) : ℂ) + ((447 / 800 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis3_3_13 :
    ‖Complex.exp ((-((18 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) - ((((-34319 / 50000 : ℝ) : ℂ) + ((2903 / 4000 : ℝ) : ℂ) * I))‖ ≤ (3049 / 1000000 : ℝ) := by
  have hexp : Complex.exp ((-((18 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) =
      Complex.exp ((-((17 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 125000 : ℝ)) cis3_3_12 cis3_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-20703 / 25000 : ℝ) : ℂ) + ((447 / 800 : ℝ) : ℂ) * I)) * ((((24397 / 25000 : ℝ) : ℂ) + ((-21793 / 100000 : ℝ) : ℂ) * I)) - ((((-34319 / 50000 : ℝ) : ℂ) + ((2903 / 4000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis3_3_14 :
    ‖Complex.exp ((-((19 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) - ((((-25583 / 50000 : ℝ) : ℂ) + ((85783 / 100000 : ℝ) : ℂ) * I))‖ ≤ (1631 / 500000 : ℝ) := by
  have hexp : Complex.exp ((-((19 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) =
      Complex.exp ((-((18 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cis3_3_13 cis3_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-34319 / 50000 : ℝ) : ℂ) + ((2903 / 4000 : ℝ) : ℂ) * I)) * ((((24397 / 25000 : ℝ) : ℂ) + ((-21793 / 100000 : ℝ) : ℂ) * I)) - ((((-25583 / 50000 : ℝ) : ℂ) + ((85783 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis3_3_15 :
    ‖Complex.exp ((-((4 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) - ((((-31237 / 100000 : ℝ) : ℂ) + ((18973 / 20000 : ℝ) : ℂ) * I))‖ ≤ (3477 / 1000000 : ℝ) := by
  have hexp : Complex.exp ((-((4 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) =
      Complex.exp ((-((19 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis3_3_14 cis3_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-25583 / 50000 : ℝ) : ℂ) + ((85783 / 100000 : ℝ) : ℂ) * I)) * ((((24397 / 25000 : ℝ) : ℂ) + ((-21793 / 100000 : ℝ) : ℂ) * I)) - ((((-31237 / 100000 : ℝ) : ℂ) + ((18973 / 20000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis3_3_16 :
    ‖Complex.exp ((-((21 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) - ((((-981 / 10000 : ℝ) : ℂ) + ((12423 / 12500 : ℝ) : ℂ) * I))‖ ≤ (3693 / 1000000 : ℝ) := by
  have hexp : Complex.exp ((-((21 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) =
      Complex.exp ((-((4 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 125000 : ℝ)) cis3_3_15 cis3_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-31237 / 100000 : ℝ) : ℂ) + ((18973 / 20000 : ℝ) : ℂ) * I)) * ((((24397 / 25000 : ℝ) : ℂ) + ((-21793 / 100000 : ℝ) : ℂ) * I)) - ((((-981 / 10000 : ℝ) : ℂ) + ((12423 / 12500 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_5_0 :
    ‖Complex.exp ((-((1 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) - ((((-3861 / 100000 : ℝ) : ℂ) + ((-99917 / 100000 : ℝ) : ℂ) * I))‖ ≤ (3 / 15625 : ℝ) := by
  have hlog := log5_bounds
  have hd : |((1 : ℝ) * Real.log 5) / 16 - (10059 / 100000 : ℝ)| ≤ (1 / 2500000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (10059 / 100000 : ℝ)) (c0 := (49747 / 50000 : ℝ)) (s0 := (-5021 / 50000 : ℝ))
    (c1 := (48991 / 50000 : ℝ)) (s1 := (-9991 / 50000 : ℝ)) (c2 := (23003 / 25000 : ℝ)) (s2 := (-19579 / 50000 : ℝ))
    (c3 := (69329 / 100000 : ℝ)) (s3 := (-3603 / 5000 : ℝ)) (c4 := (-3861 / 100000 : ℝ)) (s4 := (-99917 / 100000 : ℝ))
    (ε0 := (71 / 10000000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis5_5_step :
    ‖Complex.exp ((-((1 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) - ((((47427 / 50000 : ℝ) : ℂ) + ((-7909 / 25000 : ℝ) : ℂ) * I))‖ ≤ (137 / 500000 : ℝ) := by
  have hlog := log5_bounds
  have hd : |((1 / 5 : ℝ) * Real.log 5) / 16 - (503 / 25000 : ℝ)| ≤ (21 / 10000000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (503 / 25000 : ℝ)) (c0 := (99979 / 100000 : ℝ)) (s0 := (-503 / 25000 : ℝ))
    (c1 := (49959 / 50000 : ℝ)) (s1 := (-4023 / 100000 : ℝ)) (c2 := (49837 / 50000 : ℝ)) (s2 := (-8039 / 100000 : ℝ))
    (c3 := (98703 / 100000 : ℝ)) (s3 := (-8013 / 50000 : ℝ)) (c4 := (47427 / 50000 : ℝ)) (s4 := (-7909 / 25000 : ℝ))
    (ε0 := (111 / 10000000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis5_5_1 :
    ‖Complex.exp ((-((6 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) - ((((-4409 / 12500 : ℝ) : ℂ) + ((-46777 / 50000 : ℝ) : ℂ) * I))‖ ≤ (469 / 1000000 : ℝ) := by
  have hexp : Complex.exp ((-((6 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) =
      Complex.exp ((-((1 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) := by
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
    ‖Complex.exp ((-((7 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) - ((((-31527 / 50000 : ℝ) : ℂ) + ((-77581 / 100000 : ℝ) : ℂ) * I))‖ ≤ (187 / 250000 : ℝ) := by
  have hexp : Complex.exp ((-((7 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) =
      Complex.exp ((-((6 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) := by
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
    ‖Complex.exp ((-((8 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) - ((((-84353 / 100000 : ℝ) : ℂ) + ((-53641 / 100000 : ℝ) : ℂ) * I))‖ ≤ (513 / 500000 : ℝ) := by
  have hexp : Complex.exp ((-((8 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) =
      Complex.exp ((-((7 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) := by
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
    ‖Complex.exp ((-((9 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) - ((((-48491 / 50000 : ℝ) : ℂ) + ((-4839 / 20000 : ℝ) : ℂ) * I))‖ ≤ (163 / 125000 : ℝ) := by
  have hexp : Complex.exp ((-((9 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) =
      Complex.exp ((-((8 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) := by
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
    ‖Complex.exp ((-((2 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) - ((((-49823 / 50000 : ℝ) : ℂ) + ((7731 / 100000 : ℝ) : ℂ) * I))‖ ≤ (317 / 200000 : ℝ) := by
  have hexp : Complex.exp ((-((2 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) =
      Complex.exp ((-((9 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) := by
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
    ‖Complex.exp ((-((11 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) - ((((-11509 / 12500 : ℝ) : ℂ) + ((38857 / 100000 : ℝ) : ℂ) * I))‖ ≤ (933 / 500000 : ℝ) := by
  have hexp : Complex.exp ((-((11 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) =
      Complex.exp ((-((2 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) := by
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
    ‖Complex.exp ((-((12 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) - ((((-75041 / 100000 : ℝ) : ℂ) + ((13197 / 20000 : ℝ) : ℂ) * I))‖ ≤ (429 / 200000 : ℝ) := by
  have hexp : Complex.exp ((-((12 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) =
      Complex.exp ((-((11 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) := by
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
    ‖Complex.exp ((-((13 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) - ((((-1572 / 3125 : ℝ) : ℂ) + ((86329 / 100000 : ℝ) : ℂ) * I))‖ ≤ (2427 / 1000000 : ℝ) := by
  have hexp : Complex.exp ((-((13 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) =
      Complex.exp ((-((12 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) := by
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
    ‖Complex.exp ((-((14 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) - ((((-5101 / 25000 : ℝ) : ℂ) + ((97801 / 100000 : ℝ) : ℂ) * I))‖ ≤ (677 / 250000 : ℝ) := by
  have hexp : Complex.exp ((-((14 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) =
      Complex.exp ((-((13 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) := by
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
    ‖Complex.exp ((-((3 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) - ((((5793 / 50000 : ℝ) : ℂ) + ((99223 / 100000 : ℝ) : ℂ) * I))‖ ≤ (2987 / 1000000 : ℝ) := by
  have hexp : Complex.exp ((-((3 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) =
      Complex.exp ((-((14 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) := by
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
    ‖Complex.exp ((-((16 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) - ((((2119 / 5000 : ℝ) : ℂ) + ((22613 / 25000 : ℝ) : ℂ) * I))‖ ≤ (653 / 200000 : ℝ) := by
  have hexp : Complex.exp ((-((16 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) =
      Complex.exp ((-((3 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) := by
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
    ‖Complex.exp ((-((17 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) - ((((13763 / 20000 : ℝ) : ℂ) + ((7239 / 10000 : ℝ) : ℂ) * I))‖ ≤ (443 / 125000 : ℝ) := by
  have hexp : Complex.exp ((-((17 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) =
      Complex.exp ((-((16 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) := by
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
    ‖Complex.exp ((-((18 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) - ((((3527 / 4000 : ℝ) : ℂ) + ((23447 / 50000 : ℝ) : ℂ) * I))‖ ≤ (239 / 62500 : ℝ) := by
  have hexp : Complex.exp ((-((18 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) =
      Complex.exp ((-((17 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) := by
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
    ‖Complex.exp ((-((19 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) - ((((98473 / 100000 : ℝ) : ℂ) + ((8293 / 50000 : ℝ) : ℂ) * I))‖ ≤ (2051 / 500000 : ℝ) := by
  have hexp : Complex.exp ((-((19 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) =
      Complex.exp ((-((18 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) := by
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
    ‖Complex.exp ((-((4 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) - ((((98653 / 100000 : ℝ) : ℂ) + ((-771 / 5000 : ℝ) : ℂ) * I))‖ ≤ (137 / 31250 : ℝ) := by
  have hexp : Complex.exp ((-((4 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) =
      Complex.exp ((-((19 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) := by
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
    ‖Complex.exp ((-((21 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) - ((((44349 / 50000 : ℝ) : ℂ) + ((-11459 / 25000 : ℝ) : ℂ) * I))‖ ≤ (2331 / 500000 : ℝ) := by
  have hexp : Complex.exp ((-((21 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) =
      Complex.exp ((-((4 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 5 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis5_5_15 cis5_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((98653 / 100000 : ℝ) : ℂ) + ((-771 / 5000 : ℝ) : ℂ) * I)) * ((((47427 / 50000 : ℝ) : ℂ) + ((-7909 / 25000 : ℝ) : ℂ) * I)) - ((((44349 / 50000 : ℝ) : ℂ) + ((-11459 / 25000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis7_7_0 :
    ‖Complex.exp ((-((1 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) - ((((-36631 / 100000 : ℝ) : ℂ) + ((-93027 / 100000 : ℝ) : ℂ) * I))‖ ≤ (377 / 1000000 : ℝ) := by
  have hlog := log7_bounds
  have hd : |((1 : ℝ) * Real.log 7) / 16 - (6081 / 50000 : ℝ)| ≤ (9 / 10000000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (6081 / 50000 : ℝ)) (c0 := (4963 / 5000 : ℝ)) (s0 := (-3033 / 25000 : ℝ))
    (c1 := (48527 / 50000 : ℝ)) (s1 := (-6021 / 25000 : ℝ)) (c2 := (44197 / 50000 : ℝ)) (s2 := (-46749 / 100000 : ℝ))
    (c3 := (1407 / 2500 : ℝ)) (s3 := (-82647 / 100000 : ℝ)) (c4 := (-36631 / 100000 : ℝ)) (s4 := (-93027 / 100000 : ℝ))
    (ε0 := (171 / 10000000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis7_7_step :
    ‖Complex.exp ((-((1 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) - ((((92519 / 100000 : ℝ) : ℂ) + ((-37941 / 100000 : ℝ) : ℂ) * I))‖ ≤ (133 / 500000 : ℝ) := by
  have hlog := log7_bounds
  have hd : |((1 / 5 : ℝ) * Real.log 7) / 16 - (76 / 3125 : ℝ)| ≤ (1 / 250000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (76 / 3125 : ℝ)) (c0 := (9997 / 10000 : ℝ)) (s0 := (-76 / 3125 : ℝ))
    (c1 := (99881 / 100000 : ℝ)) (s1 := (-4863 / 100000 : ℝ)) (c2 := (49763 / 50000 : ℝ)) (s2 := (-4857 / 50000 : ℝ))
    (c3 := (98111 / 100000 : ℝ)) (s3 := (-2417 / 12500 : ℝ)) (c4 := (92519 / 100000 : ℝ)) (s4 := (-37941 / 100000 : ℝ))
    (ε0 := (107 / 10000000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis7_7_1 :
    ‖Complex.exp ((-((6 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) - ((((-34593 / 50000 : ℝ) : ℂ) + ((-72169 / 100000 : ℝ) : ℂ) * I))‖ ≤ (81 / 125000 : ℝ) := by
  have hexp : Complex.exp ((-((6 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) =
      Complex.exp ((-((1 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cis7_7_0 cis7_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-36631 / 100000 : ℝ) : ℂ) + ((-93027 / 100000 : ℝ) : ℂ) * I)) * ((((92519 / 100000 : ℝ) : ℂ) + ((-37941 / 100000 : ℝ) : ℂ) * I)) - ((((-34593 / 50000 : ℝ) : ℂ) + ((-72169 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis7_7_2 :
    ‖Complex.exp ((-((7 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) - ((((-2856 / 3125 : ℝ) : ℂ) + ((-1013 / 2500 : ℝ) : ℂ) * I))‖ ≤ (459 / 500000 : ℝ) := by
  have hexp : Complex.exp ((-((7 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) =
      Complex.exp ((-((6 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis7_7_1 cis7_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-34593 / 50000 : ℝ) : ℂ) + ((-72169 / 100000 : ℝ) : ℂ) * I)) * ((((92519 / 100000 : ℝ) : ℂ) + ((-37941 / 100000 : ℝ) : ℂ) * I)) - ((((-2856 / 3125 : ℝ) : ℂ) + ((-1013 / 2500 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis7_7_3 :
    ‖Complex.exp ((-((8 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) - ((((-99929 / 100000 : ℝ) : ℂ) + ((-1407 / 50000 : ℝ) : ℂ) * I))‖ ≤ (1191 / 1000000 : ℝ) := by
  have hexp : Complex.exp ((-((8 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) =
      Complex.exp ((-((7 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis7_7_2 cis7_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-2856 / 3125 : ℝ) : ℂ) + ((-1013 / 2500 : ℝ) : ℂ) * I)) * ((((92519 / 100000 : ℝ) : ℂ) + ((-37941 / 100000 : ℝ) : ℂ) * I)) - ((((-99929 / 100000 : ℝ) : ℂ) + ((-1407 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis7_7_4 :
    ‖Complex.exp ((-((9 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) - ((((-93521 / 100000 : ℝ) : ℂ) + ((35311 / 100000 : ℝ) : ℂ) * I))‖ ≤ (731 / 500000 : ℝ) := by
  have hexp : Complex.exp ((-((9 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) =
      Complex.exp ((-((8 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cis7_7_3 cis7_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-99929 / 100000 : ℝ) : ℂ) + ((-1407 / 50000 : ℝ) : ℂ) * I)) * ((((92519 / 100000 : ℝ) : ℂ) + ((-37941 / 100000 : ℝ) : ℂ) * I)) - ((((-93521 / 100000 : ℝ) : ℂ) + ((35311 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis7_7_5 :
    ‖Complex.exp ((-((2 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) - ((((-73127 / 100000 : ℝ) : ℂ) + ((8519 / 12500 : ℝ) : ℂ) * I))‖ ≤ (867 / 500000 : ℝ) := by
  have hexp : Complex.exp ((-((2 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) =
      Complex.exp ((-((9 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis7_7_4 cis7_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-93521 / 100000 : ℝ) : ℂ) + ((35311 / 100000 : ℝ) : ℂ) * I)) * ((((92519 / 100000 : ℝ) : ℂ) + ((-37941 / 100000 : ℝ) : ℂ) * I)) - ((((-73127 / 100000 : ℝ) : ℂ) + ((8519 / 12500 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis7_7_6 :
    ‖Complex.exp ((-((11 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) - ((((-41799 / 100000 : ℝ) : ℂ) + ((90799 / 100000 : ℝ) : ℂ) * I))‖ ≤ (1003 / 500000 : ℝ) := by
  have hexp : Complex.exp ((-((11 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) =
      Complex.exp ((-((2 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis7_7_5 cis7_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-73127 / 100000 : ℝ) : ℂ) + ((8519 / 12500 : ℝ) : ℂ) * I)) * ((((92519 / 100000 : ℝ) : ℂ) + ((-37941 / 100000 : ℝ) : ℂ) * I)) - ((((-41799 / 100000 : ℝ) : ℂ) + ((90799 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis7_7_7 :
    ‖Complex.exp ((-((12 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) - ((((-2111 / 50000 : ℝ) : ℂ) + ((19973 / 20000 : ℝ) : ℂ) * I))‖ ≤ (569 / 250000 : ℝ) := by
  have hexp : Complex.exp ((-((12 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) =
      Complex.exp ((-((11 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis7_7_6 cis7_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-41799 / 100000 : ℝ) : ℂ) + ((90799 / 100000 : ℝ) : ℂ) * I)) * ((((92519 / 100000 : ℝ) : ℂ) + ((-37941 / 100000 : ℝ) : ℂ) * I)) - ((((-2111 / 50000 : ℝ) : ℂ) + ((19973 / 20000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis7_7_8 :
    ‖Complex.exp ((-((13 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) - ((((1062 / 3125 : ℝ) : ℂ) + ((23499 / 25000 : ℝ) : ℂ) * I))‖ ≤ (2547 / 1000000 : ℝ) := by
  have hexp : Complex.exp ((-((13 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) =
      Complex.exp ((-((12 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cis7_7_7 cis7_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-2111 / 50000 : ℝ) : ℂ) + ((19973 / 20000 : ℝ) : ℂ) * I)) * ((((92519 / 100000 : ℝ) : ℂ) + ((-37941 / 100000 : ℝ) : ℂ) * I)) - ((((1062 / 3125 : ℝ) : ℂ) + ((23499 / 25000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis7_7_9 :
    ‖Complex.exp ((-((14 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) - ((((13421 / 20000 : ℝ) : ℂ) + ((7407 / 10000 : ℝ) : ℂ) * I))‖ ≤ (141 / 50000 : ℝ) := by
  have hexp : Complex.exp ((-((14 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) =
      Complex.exp ((-((13 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis7_7_8 cis7_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((1062 / 3125 : ℝ) : ℂ) + ((23499 / 25000 : ℝ) : ℂ) * I)) * ((((92519 / 100000 : ℝ) : ℂ) + ((-37941 / 100000 : ℝ) : ℂ) * I)) - ((((13421 / 20000 : ℝ) : ℂ) + ((7407 / 10000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis7_7_10 :
    ‖Complex.exp ((-((3 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) - ((((22547 / 25000 : ℝ) : ℂ) + ((43069 / 100000 : ℝ) : ℂ) * I))‖ ≤ (1547 / 500000 : ℝ) := by
  have hexp : Complex.exp ((-((3 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) =
      Complex.exp ((-((14 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 125000 : ℝ)) cis7_7_9 cis7_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((13421 / 20000 : ℝ) : ℂ) + ((7407 / 10000 : ℝ) : ℂ) * I)) * ((((92519 / 100000 : ℝ) : ℂ) + ((-37941 / 100000 : ℝ) : ℂ) * I)) - ((((22547 / 25000 : ℝ) : ℂ) + ((43069 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis7_7_11 :
    ‖Complex.exp ((-((16 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) - ((((49891 / 50000 : ℝ) : ℂ) + ((5629 / 100000 : ℝ) : ℂ) * I))‖ ≤ (841 / 250000 : ℝ) := by
  have hexp : Complex.exp ((-((16 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) =
      Complex.exp ((-((3 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis7_7_10 cis7_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((22547 / 25000 : ℝ) : ℂ) + ((43069 / 100000 : ℝ) : ℂ) * I)) * ((((92519 / 100000 : ℝ) : ℂ) + ((-37941 / 100000 : ℝ) : ℂ) * I)) - ((((49891 / 50000 : ℝ) : ℂ) + ((5629 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis7_7_12 :
    ‖Complex.exp ((-((17 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) - ((((94453 / 100000 : ℝ) : ℂ) + ((-653 / 2000 : ℝ) : ℂ) * I))‖ ≤ (727 / 200000 : ℝ) := by
  have hexp : Complex.exp ((-((17 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) =
      Complex.exp ((-((16 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cis7_7_11 cis7_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((49891 / 50000 : ℝ) : ℂ) + ((5629 / 100000 : ℝ) : ℂ) * I)) * ((((92519 / 100000 : ℝ) : ℂ) + ((-37941 / 100000 : ℝ) : ℂ) * I)) - ((((94453 / 100000 : ℝ) : ℂ) + ((-653 / 2000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis7_7_13 :
    ‖Complex.exp ((-((18 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) - ((((74999 / 100000 : ℝ) : ℂ) + ((-16511 / 25000 : ℝ) : ℂ) * I))‖ ≤ (781 / 200000 : ℝ) := by
  have hexp : Complex.exp ((-((18 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) =
      Complex.exp ((-((17 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis7_7_12 cis7_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((94453 / 100000 : ℝ) : ℂ) + ((-653 / 2000 : ℝ) : ℂ) * I)) * ((((92519 / 100000 : ℝ) : ℂ) + ((-37941 / 100000 : ℝ) : ℂ) * I)) - ((((74999 / 100000 : ℝ) : ℂ) + ((-16511 / 25000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis7_7_14 :
    ‖Complex.exp ((-((19 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) - ((((44331 / 100000 : ℝ) : ℂ) + ((-89559 / 100000 : ℝ) : ℂ) * I))‖ ≤ (209 / 50000 : ℝ) := by
  have hexp : Complex.exp ((-((19 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) =
      Complex.exp ((-((18 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (9 / 1000000 : ℝ)) cis7_7_13 cis7_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((74999 / 100000 : ℝ) : ℂ) + ((-16511 / 25000 : ℝ) : ℂ) * I)) * ((((92519 / 100000 : ℝ) : ℂ) + ((-37941 / 100000 : ℝ) : ℂ) * I)) - ((((44331 / 100000 : ℝ) : ℂ) + ((-89559 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis7_7_15 :
    ‖Complex.exp ((-((4 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) - ((((1407 / 20000 : ℝ) : ℂ) + ((-99679 / 100000 : ℝ) : ℂ) * I))‖ ≤ (89 / 20000 : ℝ) := by
  have hexp : Complex.exp ((-((4 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) =
      Complex.exp ((-((19 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis7_7_14 cis7_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((44331 / 100000 : ℝ) : ℂ) + ((-89559 / 100000 : ℝ) : ℂ) * I)) * ((((92519 / 100000 : ℝ) : ℂ) + ((-37941 / 100000 : ℝ) : ℂ) * I)) - ((((1407 / 20000 : ℝ) : ℂ) + ((-99679 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis7_7_16 :
    ‖Complex.exp ((-((21 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) - ((((-3131 / 10000 : ℝ) : ℂ) + ((-94891 / 100000 : ℝ) : ℂ) * I))‖ ≤ (4723 / 1000000 : ℝ) := by
  have hexp : Complex.exp ((-((21 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) =
      Complex.exp ((-((4 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) *
        Complex.exp ((-((1 / 5 : ℝ) * Real.log 7 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis7_7_15 cis7_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((1407 / 20000 : ℝ) : ℂ) + ((-99679 / 100000 : ℝ) : ℂ) * I)) * ((((92519 / 100000 : ℝ) : ℂ) + ((-37941 / 100000 : ℝ) : ℂ) * I)) - ((((-3131 / 10000 : ℝ) : ℂ) + ((-94891 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma pt4_0 (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (0 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (0 : ℕ) * (1 / 5 : ℝ) : ℝ) = (1 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (0 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((1 : ℝ) : ℂ) * I by
    push_cast [ht_eq]; ring]
  refine mod4_grid_point_step χ hχ (by norm_num) cis3_3_0 cis5_5_0 cis7_7_0
    (B := (8143 / 10000 : ℝ)) (a5 := (4687 / 5000 : ℝ)) (a7 := (273 / 200 : ℝ)) (p4b := (3951 / 200 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num
  · refine norm_ge_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num

private lemma pt4_1 (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (1 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (1 : ℕ) * (1 / 5 : ℝ) : ℝ) = (6 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (1 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((6 / 5 : ℝ) : ℂ) * I by
    push_cast [ht_eq]; ring]
  refine mod4_grid_point_step χ hχ (by norm_num) cis3_3_1 cis5_5_1 cis7_7_1
    (B := (4361 / 5000 : ℝ)) (a5 := (8283 / 10000 : ℝ)) (a7 := (11869 / 10000 : ℝ)) (p4b := (25623 / 1000 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num
  · refine norm_ge_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num

private lemma pt4_2 (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (2 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (2 : ℕ) * (1 / 5 : ℝ) : ℝ) = (7 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (2 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((7 / 5 : ℝ) : ℂ) * I by
    push_cast [ht_eq]; ring]
  refine mod4_grid_point_step χ hχ (by norm_num) cis3_3_2 cis5_5_2 cis7_7_2
    (B := (9361 / 10000 : ℝ)) (a5 := (3737 / 5000 : ℝ)) (a7 := (5257 / 5000 : ℝ)) (p4b := (32947 / 1000 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num
  · refine norm_ge_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num

private lemma pt4_3 (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (3 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (3 : ℕ) * (1 / 5 : ℝ) : ℝ) = (8 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (3 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((8 / 5 : ℝ) : ℂ) * I by
    push_cast [ht_eq]; ring]
  refine mod4_grid_point_step χ hχ (by norm_num) cis3_3_3 cis5_5_3 cis7_7_3
    (B := (628 / 625 : ℝ)) (a5 := (6867 / 10000 : ℝ)) (a7 := (1183 / 1250 : ℝ)) (p4b := (8399 / 200 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num
  · refine norm_ge_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num

private lemma pt4_4 (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (4 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (4 : ℕ) * (1 / 5 : ℝ) : ℝ) = (9 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (4 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((9 / 5 : ℝ) : ℂ) * I by
    push_cast [ht_eq]; ring]
  refine mod4_grid_point_step χ hχ (by norm_num) cis3_3_4 cis5_5_4 cis7_7_4
    (B := (5383 / 5000 : ℝ)) (a5 := (6409 / 10000 : ℝ)) (a7 := (1727 / 2000 : ℝ)) (p4b := (6634 / 125 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num
  · refine norm_ge_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num

private lemma pt4_5 (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (5 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (5 : ℕ) * (1 / 5 : ℝ) : ℝ) = (2 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (5 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((2 : ℝ) : ℂ) * I by
    push_cast [ht_eq]; ring]
  refine mod4_grid_point_step χ hχ (by norm_num) cis3_3_5 cis5_5_5 cis7_7_5
    (B := (23 / 20 : ℝ)) (a5 := (3031 / 5000 : ℝ)) (a7 := (1993 / 2500 : ℝ)) (p4b := (16629 / 250 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num
  · refine norm_ge_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num

private lemma pt4_6 (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (6 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (6 : ℕ) * (1 / 5 : ℝ) : ℝ) = (11 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (6 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((11 / 5 : ℝ) : ℂ) * I by
    push_cast [ht_eq]; ring]
  refine mod4_grid_point_step χ hχ (by norm_num) cis3_3_6 cis5_5_6 cis7_7_6
    (B := (6117 / 5000 : ℝ)) (a5 := (5801 / 10000 : ℝ)) (a7 := (1487 / 2000 : ℝ)) (p4b := (82703 / 1000 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num
  · refine norm_ge_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num

private lemma pt4_7 (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (7 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (7 : ℕ) * (1 / 5 : ℝ) : ℝ) = (12 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (7 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((12 / 5 : ℝ) : ℂ) * I by
    push_cast [ht_eq]; ring]
  refine mod4_grid_point_step χ hχ (by norm_num) cis3_3_7 cis5_5_7 cis7_7_7
    (B := (3237 / 2500 : ℝ)) (a5 := (5607 / 10000 : ℝ)) (a7 := (6997 / 10000 : ℝ)) (p4b := (102043 / 1000 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num
  · refine norm_ge_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num

private lemma pt4_8 (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (8 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (8 : ℕ) * (1 / 5 : ℝ) : ℝ) = (13 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (8 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((13 / 5 : ℝ) : ℂ) * I by
    push_cast [ht_eq]; ring]
  refine mod4_grid_point_step χ hχ (by norm_num) cis3_3_8 cis5_5_8 cis7_7_8
    (B := (13623 / 10000 : ℝ)) (a5 := (1367 / 2500 : ℝ)) (a7 := (1659 / 2500 : ℝ)) (p4b := (15623 / 125 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num
  · refine norm_ge_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num

private lemma pt4_9 (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (9 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (9 : ℕ) * (1 / 5 : ℝ) : ℝ) = (14 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (9 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((14 / 5 : ℝ) : ℂ) * I by
    push_cast [ht_eq]; ring]
  refine mod4_grid_point_step χ hχ (by norm_num) cis3_3_9 cis5_5_9 cis7_7_9
    (B := (14241 / 10000 : ℝ)) (a5 := (2687 / 5000 : ℝ)) (a7 := (6339 / 10000 : ℝ)) (p4b := (19001 / 125 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num
  · refine norm_ge_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num

private lemma pt4_10 (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (10 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (10 : ℕ) * (1 / 5 : ℝ) : ℝ) = (3 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (10 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((3 : ℝ) : ℂ) * I by
    push_cast [ht_eq]; ring]
  refine mod4_grid_point_step χ hχ (by norm_num) cis3_3_10 cis5_5_10 cis7_7_10
    (B := (14777 / 10000 : ℝ)) (a5 := (5317 / 10000 : ℝ)) (a7 := (6093 / 10000 : ℝ)) (p4b := (91819 / 500 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num
  · refine norm_ge_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num

private lemma pt4_11 (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (11 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (11 : ℕ) * (1 / 5 : ℝ) : ℝ) = (16 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (11 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((16 / 5 : ℝ) : ℂ) * I by
    push_cast [ht_eq]; ring]
  refine mod4_grid_point_step χ hχ (by norm_num) cis3_3_11 cis5_5_11 cis7_7_11
    (B := (15211 / 10000 : ℝ)) (a5 := (5293 / 10000 : ℝ)) (a7 := (589 / 1000 : ℝ)) (p4b := (27554 / 125 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num
  · refine norm_ge_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num

private lemma pt4_12 (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (12 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (12 : ℕ) * (1 / 5 : ℝ) : ℝ) = (17 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (12 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((17 / 5 : ℝ) : ℂ) * I by
    push_cast [ht_eq]; ring]
  refine mod4_grid_point_step χ hχ (by norm_num) cis3_3_12 cis5_5_12 cis7_7_12
    (B := (15519 / 10000 : ℝ)) (a5 := (5297 / 10000 : ℝ)) (a7 := (1431 / 2500 : ℝ)) (p4b := (262987 / 1000 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num
  · refine norm_ge_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num

private lemma pt4_13 (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (13 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (13 : ℕ) * (1 / 5 : ℝ) : ℝ) = (18 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (13 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((18 / 5 : ℝ) : ℂ) * I by
    push_cast [ht_eq]; ring]
  refine mod4_grid_point_step χ hχ (by norm_num) cis3_3_13 cis5_5_13 cis7_7_13
    (B := (7839 / 5000 : ℝ)) (a5 := (2663 / 5000 : ℝ)) (a7 := (1397 / 2500 : ℝ)) (p4b := (311937 / 1000 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num
  · refine norm_ge_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num

private lemma pt4_14 (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (14 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (14 : ℕ) * (1 / 5 : ℝ) : ℝ) = (19 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (14 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((19 / 5 : ℝ) : ℂ) * I by
    push_cast [ht_eq]; ring]
  refine mod4_grid_point_step χ hχ (by norm_num) cis3_3_14 cis5_5_14 cis7_7_14
    (B := (7833 / 5000 : ℝ)) (a5 := (5377 / 10000 : ℝ)) (a7 := (137 / 250 : ℝ)) (p4b := (73591 / 200 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num
  · refine norm_ge_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num

private lemma pt4_15 (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (15 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (15 : ℕ) * (1 / 5 : ℝ) : ℝ) = (4 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (15 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((4 : ℝ) : ℂ) * I by
    push_cast [ht_eq]; ring]
  refine mod4_grid_point_step χ hχ (by norm_num) cis3_3_15 cis5_5_15 cis7_7_15
    (B := (15461 / 10000 : ℝ)) (a5 := (5449 / 10000 : ℝ)) (a7 := (1079 / 2000 : ℝ)) (p4b := (431751 / 1000 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num
  · refine norm_ge_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num

private lemma pt4_16 (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (16 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (16 : ℕ) * (1 / 5 : ℝ) : ℝ) = (21 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (16 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((21 / 5 : ℝ) : ℂ) * I by
    push_cast [ht_eq]; ring]
  refine mod4_grid_point_step χ hχ (by norm_num) cis3_3_16 cis5_5_16 cis7_7_16
    (B := (7523 / 5000 : ℝ)) (a5 := (277 / 500 : ℝ)) (a7 := (5331 / 10000 : ℝ)) (p4b := (252037 / 500 : ℝ))
    ?_ ?_ ?_ ?_ (by norm_num)
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  · refine norm_le_of_sq (by norm_num) ?_
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num
  · refine norm_ge_of_sq (by norm_num) ?_
    simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num

end LineGrid4Helpers

variable {q : ℕ} [NeZero q] in
theorem solution (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 4) :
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
  have hk_lt : k < 17 := by
    by_contra hge
    have hk17 : (17 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_not_gt hge
    linarith
  interval_cases k
  · exact pt4_0 χ hχ
  · exact pt4_1 χ hχ
  · exact pt4_2 χ hχ
  · exact pt4_3 χ hχ
  · exact pt4_4 χ hχ
  · exact pt4_5 χ hχ
  · exact pt4_6 χ hχ
  · exact pt4_7 χ hχ
  · exact pt4_8 χ hχ
  · exact pt4_9 χ hχ
  · exact pt4_10 χ hχ
  · exact pt4_11 χ hχ
  · exact pt4_12 χ hχ
  · exact pt4_13 χ hχ
  · exact pt4_14 χ hχ
  · exact pt4_15 χ hχ
  · exact pt4_16 χ hχ
