-- Prove2me | solution 1 for LL_WindowLineGrid1201.line_grid_five
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-05T10:00:57.796485+00:00
-- url     : https://prove2.me/submissions/1f802df8-d7b4-4a24-83e0-5da94526b4c7

import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

open Complex Set

section LineGrid5Helpers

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



private lemma prim_mod5 (χ : DirichletCharacter ℂ 5) (hχ : χ.IsPrimitive) :
    χ 0 = 0 ∧ χ 1 = 1 ∧
      ((χ 2 = -1 ∧ χ 3 = -1 ∧ χ 4 = 1) ∨
       (χ 2 = I ∧ χ 3 = -I ∧ χ 4 = -1) ∨
       (χ 2 = -I ∧ χ 3 = I ∧ χ 4 = -1)) := by
  have h0nu : ¬ IsUnit (0 : ZMod 5) := fun ⟨u, hu⟩ => by
    have h1u : (u : ZMod 5) * ↑u⁻¹ = 1 := Units.mul_inv u
    rw [hu, zero_mul] at h1u; exact absurd h1u (by decide)
  have h0 : χ 0 = 0 := χ.map_nonunit h0nu
  have h1 : χ 1 = 1 := χ.map_one
  have hne : χ ≠ 1 := by
    intro h; rw [h] at hχ
    have h1c : (1 : DirichletCharacter ℂ 5).conductor = 1 := DirichletCharacter.conductor_one
    have h5c : (1 : DirichletCharacter ℂ 5).conductor = 5 := hχ
    omega
  have h4eq : χ 4 = χ 2 * χ 2 := by
    rw [← map_mul, show (2 : ZMod 5) * 2 = 4 by decide]
  have h3eq : χ 3 = χ 2 * χ 4 := by
    rw [← map_mul, show (2 : ZMod 5) * 4 = 3 by decide]
  have hpow4 : χ 2 ^ 4 = 1 := by
    rw [← map_pow, show (2 : ZMod 5) ^ 4 = 1 by decide]; exact h1
  have h2ne1 : χ 2 ≠ 1 := by
    intro h2; apply hne; ext u
    have hlt : (u : ZMod 5).val < 5 := ZMod.val_lt (u : ZMod 5)
    have hveq : ((u : ZMod 5).val : ZMod 5) = u := ZMod.natCast_zmod_val (u : ZMod 5)
    rw [MulChar.one_apply u.isUnit]
    have h4val : χ 4 = 1 := by rw [h4eq, h2, mul_one]
    have h3val : χ 3 = 1 := by rw [h3eq, h2, h4val, mul_one]
    interval_cases hv : (u : ZMod 5).val
    · exfalso; exact h0nu (by rw [← show ((0 : ℕ) : ZMod 5) = 0 from rfl, hveq]; exact u.isUnit)
    · rw [← hveq]; simp [h1]
    · rw [← hveq]; simp [h2]
    · rw [← hveq]; simp [h3val]
    · rw [← hveq]; simp [h4val]
  have hfac : (χ 2 - 1) * (χ 2 + 1) * (χ 2 - I) * (χ 2 + I) = 0 := by
    calc (χ 2 - 1) * (χ 2 + 1) * (χ 2 - I) * (χ 2 + I)
        = (χ 2 ^ 2 - 1) * (χ 2 ^ 2 - I ^ 2) := by ring
      _ = (χ 2 ^ 2 - 1) * (χ 2 ^ 2 + 1) := by rw [Complex.I_sq]; ring
      _ = χ 2 ^ 4 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hpow4
  refine ⟨h0, h1, ?_⟩
  rcases mul_eq_zero.mp hfac with h123 | h4c
  · rcases mul_eq_zero.mp h123 with h12 | h3c
    · rcases mul_eq_zero.mp h12 with h1c | h2c
      · exact absurd (sub_eq_zero.mp h1c) h2ne1
      · have h2m : χ 2 = -1 := by linear_combination h2c
        left; refine ⟨h2m, ?_, ?_⟩
        · rw [h3eq, h4eq, h2m]; ring
        · rw [h4eq, h2m]; ring
    · have h2i : χ 2 = I := sub_eq_zero.mp h3c
      right; left; refine ⟨h2i, ?_, ?_⟩
      · rw [h3eq, h4eq, h2i]
        calc I * (I * I) = I * I ^ 2 := by ring
          _ = -I := by rw [Complex.I_sq]; ring
      · rw [h4eq, h2i, ← sq, Complex.I_sq]
  · have h2mi : χ 2 = -I := by linear_combination h4c
    right; right; refine ⟨h2mi, ?_, ?_⟩
    · rw [h3eq, h4eq, h2mi]
      calc (-I) * ((-I) * (-I)) = -(I * I ^ 2) := by ring
        _ = I := by rw [Complex.I_sq]; ring
    · rw [h4eq, h2mi]
      calc (-I) * (-I) = I ^ 2 := by ring
        _ = -1 := Complex.I_sq

private noncomputable def main5 (c2 c3 c4 : ℂ) (s : ℂ) : ℂ :=
  1 + c2 * (2 : ℂ) ^ (-s) + c3 * (3 : ℂ) ^ (-s) + c4 * (4 : ℂ) ^ (-s) +
    em4Aq 5 6 s * (6 : ℂ) ^ (-s) + c2 * em4Aq 5 7 s * (7 : ℂ) ^ (-s) +
    c3 * em4Aq 5 8 s * (8 : ℂ) ^ (-s) + c4 * em4Aq 5 9 s * (9 : ℂ) ^ (-s)

private lemma LFunction_mod5_em4 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) {c2 c3 c4 : ℂ}
    (hc2 : χ 2 = c2) (hc3 : χ 3 = c3) (hc4 : χ 4 = c4)
    (hn2 : ‖c2‖ ≤ 1) (hn3 : ‖c3‖ ≤ 1) (hn4 : ‖c4‖ ≤ 1)
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    ‖DirichletCharacter.LFunction χ s - main5 c2 c3 c4 s‖ ≤
      ‖s * (s + 1) * (s + 2) * (s + 3)‖ * (5 : ℝ) ^ (-s.re) *
        ((1 + 1 / 5 : ℝ) ^ (-s.re - 3) + (1 + 2 / 5 : ℝ) ^ (-s.re - 3) +
         (1 + 3 / 5 : ℝ) ^ (-s.re - 3) + (1 + 4 / 5 : ℝ) ^ (-s.re - 3)) / (720 * (s.re + 3)) := by
  have hL : DirichletCharacter.LFunction χ s =
      (5 : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc (1 : ℕ) 5, χ (a : ZMod 5) *
        HurwitzZeta.hurwitzZeta (((a : ℝ) / (5 : ℝ) : ℝ) : UnitAddCircle) s := by
    rw [DirichletCharacter.LFunction, ZMod.LFunction]
    congr 1; rw [zmod_Icc_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [toAddCircle_of_Icc ha]; push_cast; rfl
  have hexp : ∑ a ∈ Finset.Icc (1 : ℕ) 5, χ (a : ZMod 5) *
      HurwitzZeta.hurwitzZeta (((a : ℝ) / (5 : ℝ) : ℝ) : UnitAddCircle) s =
      HurwitzZeta.hurwitzZeta (((1 : ℝ) / (5 : ℝ) : ℝ) : UnitAddCircle) s +
      c2 * HurwitzZeta.hurwitzZeta (((2 : ℝ) / (5 : ℝ) : ℝ) : UnitAddCircle) s +
      c3 * HurwitzZeta.hurwitzZeta (((3 : ℝ) / (5 : ℝ) : ℝ) : UnitAddCircle) s +
      c4 * HurwitzZeta.hurwitzZeta (((4 : ℝ) / (5 : ℝ) : ℝ) : UnitAddCircle) s := by
    rw [show Finset.Icc (1 : ℕ) 5 = {1, 2, 3, 4, 5} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    have h5z : ((5 : ℕ) : ZMod 5) = 0 := by decide
    rw [show ((1 : ℕ) : ZMod 5) = 1 from rfl, show ((2 : ℕ) : ZMod 5) = 2 from rfl,
      show ((3 : ℕ) : ZMod 5) = 3 from rfl, show ((4 : ℕ) : ZMod 5) = 4 from rfl,
      h5z, h0, h1, hc2, hc3, hc4]
    push_cast; ring
  have he1 := hurwitzZeta_em4_eq (α := 1 / 5) (by norm_num) (by norm_num) hs0 hs1
  have he2 := hurwitzZeta_em4_eq (α := 2 / 5) (by norm_num) (by norm_num) hs0 hs1
  have he3 := hurwitzZeta_em4_eq (α := 3 / 5) (by norm_num) (by norm_num) hs0 hs1
  have he4 := hurwitzZeta_em4_eq (α := 4 / 5) (by norm_num) (by norm_num) hs0 hs1
  have qt1 := q_mul_em4HzMain (q := 5) (x := 1) (by norm_num) (by norm_num) s
  have qt2 := q_mul_em4HzMain (q := 5) (x := 2) (by norm_num) (by norm_num) s
  have qt3 := q_mul_em4HzMain (q := 5) (x := 3) (by norm_num) (by norm_num) s
  have qt4 := q_mul_em4HzMain (q := 5) (x := 4) (by norm_num) (by norm_num) s
  norm_num at qt1 qt2 qt3 qt4
  have hdiff : DirichletCharacter.LFunction χ s - main5 c2 c3 c4 s =
      -(s * (s + 1) * (s + 2) * (s + 3)) * ((5 : ℂ) ^ (-s) *
        (em4Sum (1 / 5) s + c2 * em4Sum (2 / 5) s + c3 * em4Sum (3 / 5) s + c4 * em4Sum (4 / 5) s)) := by
    rw [hL, hexp, he1, he2, he3, he4]
    unfold main5
    calc (5 : ℂ) ^ (-s) *
          ((em4HzMain (1 / 5) s - s * (s + 1) * (s + 2) * (s + 3) * em4Sum (1 / 5) s) +
           c2 * (em4HzMain (2 / 5) s - s * (s + 1) * (s + 2) * (s + 3) * em4Sum (2 / 5) s) +
           c3 * (em4HzMain (3 / 5) s - s * (s + 1) * (s + 2) * (s + 3) * em4Sum (3 / 5) s) +
           c4 * (em4HzMain (4 / 5) s - s * (s + 1) * (s + 2) * (s + 3) * em4Sum (4 / 5) s)) -
          (1 + c2 * (2 : ℂ) ^ (-s) + c3 * (3 : ℂ) ^ (-s) + c4 * (4 : ℂ) ^ (-s) +
            em4Aq 5 6 s * (6 : ℂ) ^ (-s) + c2 * em4Aq 5 7 s * (7 : ℂ) ^ (-s) +
            c3 * em4Aq 5 8 s * (8 : ℂ) ^ (-s) + c4 * em4Aq 5 9 s * (9 : ℂ) ^ (-s))
        = ((5 : ℂ) ^ (-s) * em4HzMain (1 / 5) s +
            c2 * ((5 : ℂ) ^ (-s) * em4HzMain (2 / 5) s) +
            c3 * ((5 : ℂ) ^ (-s) * em4HzMain (3 / 5) s) +
            c4 * ((5 : ℂ) ^ (-s) * em4HzMain (4 / 5) s)) -
          (1 + c2 * (2 : ℂ) ^ (-s) + c3 * (3 : ℂ) ^ (-s) + c4 * (4 : ℂ) ^ (-s) +
            em4Aq 5 6 s * (6 : ℂ) ^ (-s) + c2 * em4Aq 5 7 s * (7 : ℂ) ^ (-s) +
            c3 * em4Aq 5 8 s * (8 : ℂ) ^ (-s) + c4 * em4Aq 5 9 s * (9 : ℂ) ^ (-s)) -
          s * (s + 1) * (s + 2) * (s + 3) * ((5 : ℂ) ^ (-s) *
            (em4Sum (1 / 5) s + c2 * em4Sum (2 / 5) s + c3 * em4Sum (3 / 5) s + c4 * em4Sum (4 / 5) s)) := by ring
      _ = _ := by rw [qt1, qt2, qt3, qt4]; simp; ring
  rw [hdiff, norm_mul (-(s * (s + 1) * (s + 2) * (s + 3))), norm_neg, norm_mul ((5 : ℂ) ^ (-s))]
  have h5n : ‖(5 : ℂ) ^ (-s)‖ = (5 : ℝ) ^ (-s.re) := by
    rw [show (5 : ℂ) = ((5 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.neg_re]
  rw [h5n]
  have hs1n := em4Sum_norm_le (α := 1 / 5) (by norm_num) hs0
  have hs2n := em4Sum_norm_le (α := 2 / 5) (by norm_num) hs0
  have hs3n := em4Sum_norm_le (α := 3 / 5) (by norm_num) hs0
  have hs4n := em4Sum_norm_le (α := 4 / 5) (by norm_num) hs0
  have hsum : ‖em4Sum (1 / 5) s + c2 * em4Sum (2 / 5) s + c3 * em4Sum (3 / 5) s + c4 * em4Sum (4 / 5) s‖ ≤
      ((1 + 1 / 5 : ℝ) ^ (-s.re - 3) + (1 + 2 / 5 : ℝ) ^ (-s.re - 3) +
       (1 + 3 / 5 : ℝ) ^ (-s.re - 3) + (1 + 4 / 5 : ℝ) ^ (-s.re - 3)) / (720 * (s.re + 3)) := by
    have t1 := norm_add_le (em4Sum (1 / 5) s + c2 * em4Sum (2 / 5) s + c3 * em4Sum (3 / 5) s) (c4 * em4Sum (4 / 5) s)
    have t2 := norm_add_le (em4Sum (1 / 5) s + c2 * em4Sum (2 / 5) s) (c3 * em4Sum (3 / 5) s)
    have t3 := norm_add_le (em4Sum (1 / 5) s) (c2 * em4Sum (2 / 5) s)
    rw [norm_mul] at t1 t2 t3
    have m2 := mul_le_mul hn2 hs2n (norm_nonneg _) zero_le_one
    have m3 := mul_le_mul hn3 hs3n (norm_nonneg _) zero_le_one
    have m4 := mul_le_mul hn4 hs4n (norm_nonneg _) zero_le_one
    simp only [add_div]
    linarith
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 5) (-s.re)))
    (norm_nonneg (s * (s + 1) * (s + 2) * (s + 3)))
  refine hmul.trans_eq ?_
  ring

private lemma mod5_grid_point_step (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) {c2 c3 c4 : ℂ}
    (hc2 : χ 2 = c2) (hc3 : χ 3 = c3) (hc4 : χ 4 = c4)
    (hn2 : ‖c2‖ ≤ 1) (hn3 : ‖c3‖ ≤ 1) (hn4 : ‖c4‖ ≤ 1)
    {t : ℝ} (ht : 1 ≤ t)
    {u2 u3 u4 u6 u7 u8 u9 : ℂ} {e2 e3 e4 e6 e7 e8 e9 : ℝ}
    (hu2 : ‖Complex.exp (-((t * Real.log 2 : ℝ) : ℂ) * I) - u2‖ ≤ e2)
    (hu3 : ‖Complex.exp (-((t * Real.log 3 : ℝ) : ℂ) * I) - u3‖ ≤ e3)
    (hu4 : ‖Complex.exp (-((t * Real.log 4 : ℝ) : ℂ) * I) - u4‖ ≤ e4)
    (hu6 : ‖Complex.exp (-((t * Real.log 6 : ℝ) : ℂ) * I) - u6‖ ≤ e6)
    (hu7 : ‖Complex.exp (-((t * Real.log 7 : ℝ) : ℂ) * I) - u7‖ ≤ e7)
    (hu8 : ‖Complex.exp (-((t * Real.log 8 : ℝ) : ℂ) * I) - u8‖ ≤ e8)
    (hu9 : ‖Complex.exp (-((t * Real.log 9 : ℝ) : ℂ) * I) - u9‖ ≤ e9)
    {B a6 a7 a8 a9 p4b : ℝ}
    (ha6 : ‖em4Aq 5 6 (1 / 2 + (t : ℂ) * I)‖ ≤ a6)
    (ha7 : ‖em4Aq 5 7 (1 / 2 + (t : ℂ) * I)‖ ≤ a7)
    (ha8 : ‖em4Aq 5 8 (1 / 2 + (t : ℂ) * I)‖ ≤ a8)
    (ha9 : ‖em4Aq 5 9 (1 / 2 + (t : ℂ) * I)‖ ≤ a9)
    (hp4b : ‖(1 / 2 + (t : ℂ) * I) * (1 / 2 + (t : ℂ) * I + 1) *
      (1 / 2 + (t : ℂ) * I + 2) * (1 / 2 + (t : ℂ) * I + 3)‖ ≤ p4b)
    (hm : B ≤ ‖1 + c2 * ((1414213 / 2000000 : ℝ) * u2) + c3 * ((5773505 / 10000000 : ℝ) * u3) +
      c4 * ((1 / 2 : ℝ) * u4) + em4Aq 5 6 (1 / 2 + (t : ℂ) * I) * ((4082485 / 10000000 : ℝ) * u6) +
      c2 * em4Aq 5 7 (1 / 2 + (t : ℂ) * I) * ((3779645 / 10000000 : ℝ) * u7) +
      c3 * em4Aq 5 8 (1 / 2 + (t : ℂ) * I) * ((3535535 / 10000000 : ℝ) * u8) +
      c4 * em4Aq 5 9 (1 / 2 + (t : ℂ) * I) * ((1 / 3 : ℝ) * u9)‖)
    (hmargin : 1 / 2 + (5 / 10000000 + 707107 / 1000000 * e2) +
      (5 / 10000000 + 577351 / 1000000 * e3) + (1 / 2 * e4) +
      a6 * (5 / 10000000 + 408249 / 1000000 * e6) +
      a7 * (5 / 10000000 + 377965 / 1000000 * e7) +
      a8 * (5 / 10000000 + 353554 / 1000000 * e8) +
      a9 * (1 / 3 * e9) +
      p4b * (447214 / 1000000 * ((125 / 216 : ℝ) + 125 / 343 + 125 / 512 + 125 / 729) / 2520) ≤ B) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + (t : ℂ) * I)‖ := by
  set s : ℂ := 1 / 2 + (t : ℂ) * I
  have hs0 : 0 < s.re := by simp [s]
  have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.im h; simp [s] at this; linarith
  have hsre : s.re = 1 / 2 := by simp [s]
  have hlem := LFunction_mod5_em4 χ h0 h1 hc2 hc3 hc4 hn2 hn3 hn4 hs0 hs1
  rw [hsre] at hlem
  have h5h : (5 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 447214 / 1000000 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    exact inv_sqrt5_bounds.2
  have hp_rpow : ∀ (a b : ℝ), 1 ≤ a → a ^ (-3 : ℝ) = b → a ^ (-(1 / 2 : ℝ) - 3) ≤ b := by
    intro a b ha heq
    have h1' := Real.rpow_le_rpow_of_exponent_le ha (by norm_num : -(1 / 2 : ℝ) - 3 ≤ -3)
    linarith
  have hp6 := hp_rpow (1 + 1 / 5) (125 / 216) (by norm_num) (by rw [Real.rpow_neg (by norm_num)]; norm_num)
  have hp7 := hp_rpow (1 + 2 / 5) (125 / 343) (by norm_num) (by rw [Real.rpow_neg (by norm_num)]; norm_num)
  have hp8 := hp_rpow (1 + 3 / 5) (125 / 512) (by norm_num) (by rw [Real.rpow_neg (by norm_num)]; norm_num)
  have hp9 := hp_rpow (1 + 4 / 5) (125 / 729) (by norm_num) (by rw [Real.rpow_neg (by norm_num)]; norm_num)
  have hrem_le : ‖s * (s + 1) * (s + 2) * (s + 3)‖ * (5 : ℝ) ^ (-(1 / 2 : ℝ)) *
      ((1 + 1 / 5 : ℝ) ^ (-(1 / 2 : ℝ) - 3) + (1 + 2 / 5 : ℝ) ^ (-(1 / 2 : ℝ) - 3) +
       (1 + 3 / 5 : ℝ) ^ (-(1 / 2 : ℝ) - 3) + (1 + 4 / 5 : ℝ) ^ (-(1 / 2 : ℝ) - 3)) / (720 * (1 / 2 + 3)) ≤
      p4b * (447214 / 1000000 * ((125 / 216 : ℝ) + 125 / 343 + 125 / 512 + 125 / 729) / 2520) := by
    rw [show (720 : ℝ) * (1 / 2 + 3) = 2520 by norm_num]
    have h1' : ‖s * (s + 1) * (s + 2) * (s + 3)‖ * (5 : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((1 + 1 / 5 : ℝ) ^ (-(1 / 2 : ℝ) - 3) + (1 + 2 / 5 : ℝ) ^ (-(1 / 2 : ℝ) - 3) +
         (1 + 3 / 5 : ℝ) ^ (-(1 / 2 : ℝ) - 3) + (1 + 4 / 5 : ℝ) ^ (-(1 / 2 : ℝ) - 3)) ≤
        p4b * ((447214 / 1000000 : ℝ) * ((125 / 216 : ℝ) + 125 / 343 + 125 / 512 + 125 / 729)) := by
      have hm1 := mul_le_mul hp4b h5h (Real.rpow_nonneg (by norm_num) _) (le_trans (norm_nonneg _) hp4b)
      have hadd : (1 + 1 / 5 : ℝ) ^ (-(1 / 2 : ℝ) - 3) + (1 + 2 / 5 : ℝ) ^ (-(1 / 2 : ℝ) - 3) +
          (1 + 3 / 5 : ℝ) ^ (-(1 / 2 : ℝ) - 3) + (1 + 4 / 5 : ℝ) ^ (-(1 / 2 : ℝ) - 3) ≤
          (125 / 216 : ℝ) + 125 / 343 + 125 / 512 + 125 / 729 := by linarith
      have hm2 := mul_le_mul hm1 hadd (by positivity)
        (mul_nonneg (le_trans (norm_nonneg _) hp4b) (by norm_num))
      linarith
    exact (div_le_div_of_nonneg_right h1' (by norm_num : (0 : ℝ) ≤ 2520)).trans_eq (by ring)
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
  have he2' : ‖(2 : ℂ) ^ (-s) - (1414213 / 2000000 : ℝ) * u2‖ ≤ 5 / 10000000 + 707107 / 1000000 * e2 := by
    simpa using herr_pow (x := 2) (r := (Real.sqrt 2)⁻¹) (r' := 1414213 / 2000000) (rb := 707107 / 1000000)
      (err_r := 5 / 10000000) (er := e2) (by norm_num) rfl
      (abs_le.mpr ⟨by linarith [inv_sqrt2_bounds.1], by linarith [inv_sqrt2_bounds.2]⟩)
      (by norm_num) (by norm_num) rfl hu2
  have he3' : ‖(3 : ℂ) ^ (-s) - (5773505 / 10000000 : ℝ) * u3‖ ≤ 5 / 10000000 + 577351 / 1000000 * e3 := by
    simpa using herr_pow (x := 3) (r := (Real.sqrt 3)⁻¹) (r' := 5773505 / 10000000) (rb := 577351 / 1000000)
      (err_r := 5 / 10000000) (er := e3) (by norm_num) rfl
      (abs_le.mpr ⟨by linarith [inv_sqrt3_bounds.1], by linarith [inv_sqrt3_bounds.2]⟩)
      (by norm_num) (by norm_num) rfl hu3
  have he4' : ‖(4 : ℂ) ^ (-s) - (1 / 2 : ℝ) * u4‖ ≤ 1 / 2 * e4 := by
    have := herr_pow (x := 4) (r := (Real.sqrt 4)⁻¹) (r' := 1 / 2) (rb := 1 / 2)
      (err_r := 0) (er := e4) (by norm_num) rfl (by rw [inv_sqrt4_eq]; norm_num)
      (by norm_num) (by norm_num) rfl hu4
    simpa using this
  have he6' : ‖(6 : ℂ) ^ (-s) - (4082485 / 10000000 : ℝ) * u6‖ ≤ 5 / 10000000 + 408249 / 1000000 * e6 := by
    simpa using herr_pow (x := 6) (r := (Real.sqrt 6)⁻¹) (r' := 4082485 / 10000000) (rb := 408249 / 1000000)
      (err_r := 5 / 10000000) (er := e6) (by norm_num) rfl
      (abs_le.mpr ⟨by linarith [inv_sqrt6_bounds.1], by linarith [inv_sqrt6_bounds.2]⟩)
      (by norm_num) (by norm_num) rfl hu6
  have he7' : ‖(7 : ℂ) ^ (-s) - (3779645 / 10000000 : ℝ) * u7‖ ≤ 5 / 10000000 + 377965 / 1000000 * e7 := by
    simpa using herr_pow (x := 7) (r := (Real.sqrt 7)⁻¹) (r' := 3779645 / 10000000) (rb := 377965 / 1000000)
      (err_r := 5 / 10000000) (er := e7) (by norm_num) rfl
      (abs_le.mpr ⟨by linarith [inv_sqrt7_bounds.1], by linarith [inv_sqrt7_bounds.2]⟩)
      (by norm_num) (by norm_num) rfl hu7
  have he8' : ‖(8 : ℂ) ^ (-s) - (3535535 / 10000000 : ℝ) * u8‖ ≤ 5 / 10000000 + 353554 / 1000000 * e8 := by
    simpa using herr_pow (x := 8) (r := (Real.sqrt 8)⁻¹) (r' := 3535535 / 10000000) (rb := 353554 / 1000000)
      (err_r := 5 / 10000000) (er := e8) (by norm_num) rfl
      (abs_le.mpr ⟨by linarith [inv_sqrt8_bounds.1], by linarith [inv_sqrt8_bounds.2]⟩)
      (by norm_num) (by norm_num) rfl hu8
  have he9' : ‖(9 : ℂ) ^ (-s) - (1 / 3 : ℝ) * u9‖ ≤ 1 / 3 * e9 := by
    have := herr_pow (x := 9) (r := (Real.sqrt 9)⁻¹) (r' := 1 / 3) (rb := 1 / 3)
      (err_r := 0) (er := e9) (by norm_num) rfl (by rw [inv_sqrt9_eq]; norm_num)
      (by norm_num) (by norm_num) rfl hu9
    simpa using this
  set M_app := 1 + c2 * ((1414213 / 2000000 : ℝ) * u2) + c3 * ((5773505 / 10000000 : ℝ) * u3) +
      c4 * ((1 / 2 : ℝ) * u4) + em4Aq 5 6 s * ((4082485 / 10000000 : ℝ) * u6) +
      c2 * em4Aq 5 7 s * ((3779645 / 10000000 : ℝ) * u7) +
      c3 * em4Aq 5 8 s * ((3535535 / 10000000 : ℝ) * u8) +
      c4 * em4Aq 5 9 s * ((1 / 3 : ℝ) * u9)
  have hMdiff : ‖main5 c2 c3 c4 s - M_app‖ ≤
      (5 / 10000000 + 707107 / 1000000 * e2) + (5 / 10000000 + 577351 / 1000000 * e3) + (1 / 2 * e4) +
      a6 * (5 / 10000000 + 408249 / 1000000 * e6) + a7 * (5 / 10000000 + 377965 / 1000000 * e7) +
      a8 * (5 / 10000000 + 353554 / 1000000 * e8) + a9 * (1 / 3 * e9) := by
    have hid : main5 c2 c3 c4 s - M_app =
        c2 * ((2 : ℂ) ^ (-s) - (1414213 / 2000000 : ℝ) * u2) +
        c3 * ((3 : ℂ) ^ (-s) - (5773505 / 10000000 : ℝ) * u3) +
        c4 * ((4 : ℂ) ^ (-s) - (1 / 2 : ℝ) * u4) +
        em4Aq 5 6 s * ((6 : ℂ) ^ (-s) - (4082485 / 10000000 : ℝ) * u6) +
        c2 * (em4Aq 5 7 s * ((7 : ℂ) ^ (-s) - (3779645 / 10000000 : ℝ) * u7)) +
        c3 * (em4Aq 5 8 s * ((8 : ℂ) ^ (-s) - (3535535 / 10000000 : ℝ) * u8)) +
        c4 * (em4Aq 5 9 s * ((9 : ℂ) ^ (-s) - (1 / 3 : ℝ) * u9)) := by
      unfold main5; dsimp [M_app]; ring
    rw [hid]
    have htri : ∀ z1 z2 z3 z4 z5 z6 z7 : ℂ,
        ‖z1 + z2 + z3 + z4 + z5 + z6 + z7‖ ≤
          ‖z1‖ + ‖z2‖ + ‖z3‖ + ‖z4‖ + ‖z5‖ + ‖z6‖ + ‖z7‖ := by
      intro z1 z2 z3 z4 z5 z6 z7
      linarith [norm_add_le (z1+z2+z3+z4+z5+z6) z7, norm_add_le (z1+z2+z3+z4+z5) z6,
        norm_add_le (z1+z2+z3+z4) z5, norm_add_le (z1+z2+z3) z4,
        norm_add_le (z1+z2) z3, norm_add_le z1 z2]
    refine (htri _ _ _ _ _ _ _).trans ?_
    simp only [norm_mul]
    have b2 := mul_le_mul hn2 he2' (norm_nonneg _) zero_le_one
    have b3 := mul_le_mul hn3 he3' (norm_nonneg _) zero_le_one
    have b4 := mul_le_mul hn4 he4' (norm_nonneg _) zero_le_one
    have b6 := mul_le_mul ha6 he6' (norm_nonneg _) (le_trans (norm_nonneg _) ha6)
    have b7 : ‖c2‖ * (‖em4Aq 5 7 s‖ * ‖(7 : ℂ) ^ (-s) - (3779645 / 10000000 : ℝ) * u7‖) ≤
        1 * (a7 * (5 / 10000000 + 377965 / 1000000 * e7)) :=
      mul_le_mul hn2 (mul_le_mul ha7 he7' (norm_nonneg _) (le_trans (norm_nonneg _) ha7)) (by positivity) zero_le_one
    have b8 : ‖c3‖ * (‖em4Aq 5 8 s‖ * ‖(8 : ℂ) ^ (-s) - (3535535 / 10000000 : ℝ) * u8‖) ≤
        1 * (a8 * (5 / 10000000 + 353554 / 1000000 * e8)) :=
      mul_le_mul hn3 (mul_le_mul ha8 he8' (norm_nonneg _) (le_trans (norm_nonneg _) ha8)) (by positivity) zero_le_one
    have b9 : ‖c4‖ * (‖em4Aq 5 9 s‖ * ‖(9 : ℂ) ^ (-s) - (1 / 3 : ℝ) * u9‖) ≤
        1 * (a9 * (1 / 3 * e9)) :=
      mul_le_mul hn4 (mul_le_mul ha9 he9' (norm_nonneg _) (le_trans (norm_nonneg _) ha9)) (by positivity) zero_le_one
    linarith
  have hrev1 := norm_sub_norm_le M_app (main5 c2 c3 c4 s)
  have hrev2 := norm_sub_norm_le (main5 c2 c3 c4 s) (DirichletCharacter.LFunction χ s)
  rw [norm_sub_rev M_app (main5 c2 c3 c4 s)] at hrev1
  rw [norm_sub_rev (main5 c2 c3 c4 s) (DirichletCharacter.LFunction χ s)] at hrev2
  linarith

private lemma em4Aq_half_it_re_im {q x t : ℝ} (hq : q ≠ 0) (hx : x ≠ 0) :
    em4Aq q x (1 / 2 + (t : ℂ) * I) =
      ((-x / (2 * q * (1 / 4 + t ^ 2)) + 1 / 2 + q / (24 * x) -
        q ^ 3 * (15 / 8 - 9 / 2 * t ^ 2) / (720 * x ^ 3) : ℝ) : ℂ) +
      ((-x * t / (q * (1 / 4 + t ^ 2)) + q * t / (12 * x) -
        q ^ 3 * (23 / 4 * t - t ^ 3) / (720 * x ^ 3) : ℝ) : ℂ) * I := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hd : (1 / 4 : ℝ) + t ^ 2 ≠ 0 := by positivity
  have hdC : (1 / 4 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
    have := Complex.ofReal_ne_zero.mpr hd
    push_cast at this; exact this
  have hs1 : (q : ℂ) * (1 / 2 + (t : ℂ) * I - 1) ≠ 0 := by
    intro h
    have h0 := (mul_eq_zero.mp h).resolve_left hqC
    have him := congrArg Complex.re h0
    simp at him; norm_num at him
  have ht1 : (x : ℂ) / ((q : ℂ) * (1 / 2 + (t : ℂ) * I - 1)) =
      ((-x / (2 * q * (1 / 4 + t ^ 2)) : ℝ) : ℂ) +
      ((-x * t / (q * (1 / 4 + t ^ 2)) : ℝ) : ℂ) * I := by
    rw [div_eq_iff hs1]
    push_cast
    have hmul : (-(x : ℂ) / (2 * (q : ℂ) * (1 / 4 + (t : ℂ) ^ 2)) +
        -(x : ℂ) * (t : ℂ) / ((q : ℂ) * (1 / 4 + (t : ℂ) ^ 2)) * I) *
        ((q : ℂ) * (1 / 2 + (t : ℂ) * I - 1)) =
        (x : ℂ) * (1 / 4 - (t : ℂ) ^ 2 * I ^ 2) / (1 / 4 + (t : ℂ) ^ 2) := by
      field_simp [hqC, hdC]; ring
    rw [hmul, Complex.I_sq,
      show (1 / 4 : ℂ) - (t : ℂ) ^ 2 * (-1) = 1 / 4 + (t : ℂ) ^ 2 by ring,
      mul_div_cancel_right₀ (x : ℂ) hdC]
  have ht3 : (q : ℂ) ^ 3 * (1 / 2 + (t : ℂ) * I) * (1 / 2 + (t : ℂ) * I + 1) * (1 / 2 + (t : ℂ) * I + 2) =
      (q : ℂ) ^ 3 * (((15 / 8 - 9 / 2 * t ^ 2 : ℝ) : ℂ) + ((23 / 4 * t - t ^ 3 : ℝ) : ℂ) * I) := by
    push_cast
    have h1 : (q : ℂ) ^ 3 * (1 / 2 + (t : ℂ) * I) * (1 / 2 + (t : ℂ) * I + 1) * (1 / 2 + (t : ℂ) * I + 2) =
        (q : ℂ) ^ 3 * (15 / 8 + 9 / 2 * (t : ℂ) ^ 2 * I ^ 2 + (23 / 4 * (t : ℂ) + (t : ℂ) ^ 3 * I ^ 2) * I) := by ring
    rw [h1, Complex.I_sq]; ring
  unfold em4Aq
  rw [ht1, ht3]
  push_cast
  field_simp [hqC, hxC, hdC]
  ring

private lemma norm_P4_half_it_le {t B : ℝ} (hB : 0 ≤ B)
    (hsq : ((1 / 4 + t ^ 2) * (9 / 4 + t ^ 2) * (25 / 4 + t ^ 2) * (49 / 4 + t ^ 2)) ≤ B ^ 2) :
    ‖(1 / 2 + (t : ℂ) * I) * (1 / 2 + (t : ℂ) * I + 1) *
      (1 / 2 + (t : ℂ) * I + 2) * (1 / 2 + (t : ℂ) * I + 3)‖ ≤ B := by
  have hsq' : ‖(1 / 2 + (t : ℂ) * I) * (1 / 2 + (t : ℂ) * I + 1) *
      (1 / 2 + (t : ℂ) * I + 2) * (1 / 2 + (t : ℂ) * I + 3)‖ ^ 2 ≤ B ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, map_mul, map_mul, map_mul,
      Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.div_ofNat_re, Complex.div_ofNat_im]
    linarith [show ((1 / 2 + (t * 0 - 0 * 1)) * (1 / 2 + (t * 0 - 0 * 1)) +
        (0 / 2 + (t * 1 + 0 * 0)) * (0 / 2 + (t * 1 + 0 * 0))) *
      ((1 / 2 + (t * 0 - 0 * 1) + 1) * (1 / 2 + (t * 0 - 0 * 1) + 1) +
        (0 / 2 + (t * 1 + 0 * 0) + 0) * (0 / 2 + (t * 1 + 0 * 0) + 0)) *
      ((1 / 2 + (t * 0 - 0 * 1) + 2) * (1 / 2 + (t * 0 - 0 * 1) + 2) +
        (0 / 2 + (t * 1 + 0 * 0) + 0) * (0 / 2 + (t * 1 + 0 * 0) + 0)) *
      ((1 / 2 + (t * 0 - 0 * 1) + 3) * (1 / 2 + (t * 0 - 0 * 1) + 3) +
        (0 / 2 + (t * 1 + 0 * 0) + 0) * (0 / 2 + (t * 1 + 0 * 0) + 0)) =
      (1 / 4 + t ^ 2) * (9 / 4 + t ^ 2) * (25 / 4 + t ^ 2) * (49 / 4 + t ^ 2) by ring]
  nlinarith [norm_nonneg ((1 / 2 + (t : ℂ) * I) * (1 / 2 + (t : ℂ) * I + 1) *
    (1 / 2 + (t : ℂ) * I + 2) * (1 / 2 + (t : ℂ) * I + 3))]

private lemma norm_re_im_le {r i B : ℝ} (hB : 0 ≤ B) (hsq : r ^ 2 + i ^ 2 ≤ B ^ 2) :
    ‖(r : ℂ) + (i : ℂ) * I‖ ≤ B := by
  have h1 : ‖(r : ℂ) + (i : ℂ) * I‖ ^ 2 ≤ B ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linarith [show (r + (i * 0 - 0 * 1)) * (r + (i * 0 - 0 * 1)) +
      (0 + (i * 1 + 0 * 0)) * (0 + (i * 1 + 0 * 0)) = r ^ 2 + i ^ 2 by ring]
  nlinarith [norm_nonneg ((r : ℂ) + (i : ℂ) * I)]

private lemma norm_re_im_ge {r i B : ℝ} (_hB : 0 ≤ B) (hsq : B ^ 2 ≤ r ^ 2 + i ^ 2) :
    B ≤ ‖(r : ℂ) + (i : ℂ) * I‖ := by
  have h1 : B ^ 2 ≤ ‖(r : ℂ) + (i : ℂ) * I‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linarith [show (r + (i * 0 - 0 * 1)) * (r + (i * 0 - 0 * 1)) +
      (0 + (i * 1 + 0 * 0)) * (0 + (i * 1 + 0 * 0)) = r ^ 2 + i ^ 2 by ring]
  nlinarith [norm_nonneg ((r : ℂ) + (i : ℂ) * I)]

private lemma mod5_Mapp_eq (c2r c2i c3r c3i c4r c4i
    u2r u2i u3r u3i u4r u4i u6r u6i u7r u7i u8r u8i u9r u9i
    a6r a6i a7r a7i a8r a8i a9r a9i : ℝ) :
    (1 : ℂ) +
      ((c2r : ℂ) + (c2i : ℂ) * I) * ((1414213 / 2000000 : ℝ) * ((u2r : ℂ) + (u2i : ℂ) * I)) +
      ((c3r : ℂ) + (c3i : ℂ) * I) * ((5773505 / 10000000 : ℝ) * ((u3r : ℂ) + (u3i : ℂ) * I)) +
      ((c4r : ℂ) + (c4i : ℂ) * I) * ((1 / 2 : ℝ) * ((u4r : ℂ) + (u4i : ℂ) * I)) +
      ((a6r : ℂ) + (a6i : ℂ) * I) * ((4082485 / 10000000 : ℝ) * ((u6r : ℂ) + (u6i : ℂ) * I)) +
      ((c2r : ℂ) + (c2i : ℂ) * I) * ((a7r : ℂ) + (a7i : ℂ) * I) * ((3779645 / 10000000 : ℝ) * ((u7r : ℂ) + (u7i : ℂ) * I)) +
      ((c3r : ℂ) + (c3i : ℂ) * I) * ((a8r : ℂ) + (a8i : ℂ) * I) * ((3535535 / 10000000 : ℝ) * ((u8r : ℂ) + (u8i : ℂ) * I)) +
      ((c4r : ℂ) + (c4i : ℂ) * I) * ((a9r : ℂ) + (a9i : ℂ) * I) * ((1 / 3 : ℝ) * ((u9r : ℂ) + (u9i : ℂ) * I)) =
      ((1 + (1414213 / 2000000 : ℝ) * (c2r * u2r - c2i * u2i) +
        (5773505 / 10000000 : ℝ) * (c3r * u3r - c3i * u3i) +
        (1 / 2 : ℝ) * (c4r * u4r - c4i * u4i) +
        (4082485 / 10000000 : ℝ) * (a6r * u6r - a6i * u6i) +
        (3779645 / 10000000 : ℝ) * ((c2r * a7r - c2i * a7i) * u7r - (c2r * a7i + c2i * a7r) * u7i) +
        (3535535 / 10000000 : ℝ) * ((c3r * a8r - c3i * a8i) * u8r - (c3r * a8i + c3i * a8r) * u8i) +
        (1 / 3 : ℝ) * ((c4r * a9r - c4i * a9i) * u9r - (c4r * a9i + c4i * a9r) * u9i) : ℝ) : ℂ) +
      (((1414213 / 2000000 : ℝ) * (c2r * u2i + c2i * u2r) +
        (5773505 / 10000000 : ℝ) * (c3r * u3i + c3i * u3r) +
        (1 / 2 : ℝ) * (c4r * u4i + c4i * u4r) +
        (4082485 / 10000000 : ℝ) * (a6r * u6i + a6i * u6r) +
        (3779645 / 10000000 : ℝ) * ((c2r * a7r - c2i * a7i) * u7i + (c2r * a7i + c2i * a7r) * u7r) +
        (3535535 / 10000000 : ℝ) * ((c3r * a8r - c3i * a8i) * u8i + (c3r * a8i + c3i * a8r) * u8r) +
        (1 / 3 : ℝ) * ((c4r * a9r - c4i * a9i) * u9i + (c4r * a9i + c4i * a9r) * u9r) : ℝ) : ℂ) * I := by
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im] <;>
    ring

private lemma mod5_Mapp_norm_ge_quad {u2r u2i u3r u3i u4r u4i u6r u6i u7r u7i u8r u8i u9r u9i
    a6r a6i a7r a7i a8r a8i a9r a9i B : ℝ} (hB : 0 ≤ B)
    (hsq : B ^ 2 ≤
      (1 - (1414213 / 2000000 : ℝ) * u2r - (5773505 / 10000000 : ℝ) * u3r + (1 / 2 : ℝ) * u4r +
        (4082485 / 10000000 : ℝ) * (a6r * u6r - a6i * u6i) -
        (3779645 / 10000000 : ℝ) * (a7r * u7r - a7i * u7i) -
        (3535535 / 10000000 : ℝ) * (a8r * u8r - a8i * u8i) +
        (1 / 3 : ℝ) * (a9r * u9r - a9i * u9i)) ^ 2 +
      (-(1414213 / 2000000 : ℝ) * u2i - (5773505 / 10000000 : ℝ) * u3i + (1 / 2 : ℝ) * u4i +
        (4082485 / 10000000 : ℝ) * (a6r * u6i + a6i * u6r) -
        (3779645 / 10000000 : ℝ) * (a7r * u7i + a7i * u7r) -
        (3535535 / 10000000 : ℝ) * (a8r * u8i + a8i * u8r) +
        (1 / 3 : ℝ) * (a9r * u9i + a9i * u9r)) ^ 2) :
    B ≤ ‖(1 : ℂ) + (-1 : ℂ) * ((1414213 / 2000000 : ℝ) * ((u2r : ℂ) + (u2i : ℂ) * I)) +
      (-1 : ℂ) * ((5773505 / 10000000 : ℝ) * ((u3r : ℂ) + (u3i : ℂ) * I)) +
      (1 : ℂ) * ((1 / 2 : ℝ) * ((u4r : ℂ) + (u4i : ℂ) * I)) +
      ((a6r : ℂ) + (a6i : ℂ) * I) * ((4082485 / 10000000 : ℝ) * ((u6r : ℂ) + (u6i : ℂ) * I)) +
      (-1 : ℂ) * ((a7r : ℂ) + (a7i : ℂ) * I) * ((3779645 / 10000000 : ℝ) * ((u7r : ℂ) + (u7i : ℂ) * I)) +
      (-1 : ℂ) * ((a8r : ℂ) + (a8i : ℂ) * I) * ((3535535 / 10000000 : ℝ) * ((u8r : ℂ) + (u8i : ℂ) * I)) +
      (1 : ℂ) * ((a9r : ℂ) + (a9i : ℂ) * I) * ((1 / 3 : ℝ) * ((u9r : ℂ) + (u9i : ℂ) * I))‖ := by
  have heq := mod5_Mapp_eq (-1) 0 (-1) 0 1 0 u2r u2i u3r u3i u4r u4i u6r u6i u7r u7i u8r u8i u9r u9i a6r a6i a7r a7i a8r a8i a9r a9i
  have hc1 : ((-1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = (-1 : ℂ) := by norm_num
  have hc2 : ((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = (1 : ℂ) := by norm_num
  rw [hc1, hc2] at heq
  rw [heq]
  refine norm_re_im_ge hB ?_
  convert hsq using 2 <;> ring

private lemma mod5_Mapp_norm_ge_I {u2r u2i u3r u3i u4r u4i u6r u6i u7r u7i u8r u8i u9r u9i
    a6r a6i a7r a7i a8r a8i a9r a9i B : ℝ} (hB : 0 ≤ B)
    (hsq : B ^ 2 ≤
      (1 - (1414213 / 2000000 : ℝ) * u2i + (5773505 / 10000000 : ℝ) * u3i - (1 / 2 : ℝ) * u4r +
        (4082485 / 10000000 : ℝ) * (a6r * u6r - a6i * u6i) -
        (3779645 / 10000000 : ℝ) * (a7i * u7r + a7r * u7i) +
        (3535535 / 10000000 : ℝ) * (a8i * u8r + a8r * u8i) -
        (1 / 3 : ℝ) * (a9r * u9r - a9i * u9i)) ^ 2 +
      ((1414213 / 2000000 : ℝ) * u2r - (5773505 / 10000000 : ℝ) * u3r - (1 / 2 : ℝ) * u4i +
        (4082485 / 10000000 : ℝ) * (a6r * u6i + a6i * u6r) +
        (3779645 / 10000000 : ℝ) * (a7r * u7r - a7i * u7i) -
        (3535535 / 10000000 : ℝ) * (a8r * u8r - a8i * u8i) -
        (1 / 3 : ℝ) * (a9r * u9i + a9i * u9r)) ^ 2) :
    B ≤ ‖(1 : ℂ) + I * ((1414213 / 2000000 : ℝ) * ((u2r : ℂ) + (u2i : ℂ) * I)) +
      (-I) * ((5773505 / 10000000 : ℝ) * ((u3r : ℂ) + (u3i : ℂ) * I)) +
      (-1 : ℂ) * ((1 / 2 : ℝ) * ((u4r : ℂ) + (u4i : ℂ) * I)) +
      ((a6r : ℂ) + (a6i : ℂ) * I) * ((4082485 / 10000000 : ℝ) * ((u6r : ℂ) + (u6i : ℂ) * I)) +
      I * ((a7r : ℂ) + (a7i : ℂ) * I) * ((3779645 / 10000000 : ℝ) * ((u7r : ℂ) + (u7i : ℂ) * I)) +
      (-I) * ((a8r : ℂ) + (a8i : ℂ) * I) * ((3535535 / 10000000 : ℝ) * ((u8r : ℂ) + (u8i : ℂ) * I)) +
      (-1 : ℂ) * ((a9r : ℂ) + (a9i : ℂ) * I) * ((1 / 3 : ℝ) * ((u9r : ℂ) + (u9i : ℂ) * I))‖ := by
  have heq := mod5_Mapp_eq 0 1 0 (-1) (-1) 0 u2r u2i u3r u3i u4r u4i u6r u6i u7r u7i u8r u8i u9r u9i a6r a6i a7r a7i a8r a8i a9r a9i
  have hc1 : ((0 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I = I := by norm_num
  have hc2 : ((0 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * I = -I := by norm_num
  have hc3 : ((-1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = (-1 : ℂ) := by norm_num
  rw [hc1, hc2, hc3] at heq
  rw [heq]
  refine norm_re_im_ge hB ?_
  convert hsq using 2 <;> ring

private lemma mod5_Mapp_norm_ge_mI {u2r u2i u3r u3i u4r u4i u6r u6i u7r u7i u8r u8i u9r u9i
    a6r a6i a7r a7i a8r a8i a9r a9i B : ℝ} (hB : 0 ≤ B)
    (hsq : B ^ 2 ≤
      (1 + (1414213 / 2000000 : ℝ) * u2i - (5773505 / 10000000 : ℝ) * u3i - (1 / 2 : ℝ) * u4r +
        (4082485 / 10000000 : ℝ) * (a6r * u6r - a6i * u6i) +
        (3779645 / 10000000 : ℝ) * (a7i * u7r + a7r * u7i) -
        (3535535 / 10000000 : ℝ) * (a8i * u8r + a8r * u8i) -
        (1 / 3 : ℝ) * (a9r * u9r - a9i * u9i)) ^ 2 +
      (-(1414213 / 2000000 : ℝ) * u2r + (5773505 / 10000000 : ℝ) * u3r - (1 / 2 : ℝ) * u4i +
        (4082485 / 10000000 : ℝ) * (a6r * u6i + a6i * u6r) -
        (3779645 / 10000000 : ℝ) * (a7r * u7r - a7i * u7i) +
        (3535535 / 10000000 : ℝ) * (a8r * u8r - a8i * u8i) -
        (1 / 3 : ℝ) * (a9r * u9i + a9i * u9r)) ^ 2) :
    B ≤ ‖(1 : ℂ) + (-I) * ((1414213 / 2000000 : ℝ) * ((u2r : ℂ) + (u2i : ℂ) * I)) +
      I * ((5773505 / 10000000 : ℝ) * ((u3r : ℂ) + (u3i : ℂ) * I)) +
      (-1 : ℂ) * ((1 / 2 : ℝ) * ((u4r : ℂ) + (u4i : ℂ) * I)) +
      ((a6r : ℂ) + (a6i : ℂ) * I) * ((4082485 / 10000000 : ℝ) * ((u6r : ℂ) + (u6i : ℂ) * I)) +
      (-I) * ((a7r : ℂ) + (a7i : ℂ) * I) * ((3779645 / 10000000 : ℝ) * ((u7r : ℂ) + (u7i : ℂ) * I)) +
      I * ((a8r : ℂ) + (a8i : ℂ) * I) * ((3535535 / 10000000 : ℝ) * ((u8r : ℂ) + (u8i : ℂ) * I)) +
      (-1 : ℂ) * ((a9r : ℂ) + (a9i : ℂ) * I) * ((1 / 3 : ℝ) * ((u9r : ℂ) + (u9i : ℂ) * I))‖ := by
  have heq := mod5_Mapp_eq 0 (-1) 0 1 (-1) 0 u2r u2i u3r u3i u4r u4i u6r u6i u7r u7i u8r u8i u9r u9i a6r a6i a7r a7i a8r a8i a9r a9i
  have hc1 : ((0 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I = I := by norm_num
  have hc2 : ((0 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * I = -I := by norm_num
  have hc3 : ((-1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = (-1 : ℂ) := by norm_num
  rw [hc1, hc2, hc3] at heq
  rw [heq]
  refine norm_re_im_ge hB ?_
  convert hsq using 2 <;> ring


private lemma cis5_2_0 :
    ‖Complex.exp (-((1 : ℝ) * Real.log 2 : ℝ) * I) - ((((76913 / 100000 : ℝ) : ℂ) + ((-12779 / 20000 : ℝ) : ℂ) * I))‖ ≤ (207 / 1000000 : ℝ) := by
  have hlog := log2_bounds
  have hd : |((1 : ℝ) * Real.log 2) / 16 - (1083 / 25000 : ℝ)| ≤ (9 / 5000000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (1083 / 25000 : ℝ)) (c0 := (49953 / 50000 : ℝ)) (s0 := (-4331 / 100000 : ℝ))
    (c1 := (12453 / 12500 : ℝ)) (s1 := (-4327 / 50000 : ℝ)) (c2 := (197 / 200 : ℝ)) (s2 := (-17243 / 100000 : ℝ))
    (c3 := (94049 / 100000 : ℝ)) (s3 := (-33969 / 100000 : ℝ)) (c4 := (76913 / 100000 : ℝ)) (s4 := (-12779 / 20000 : ℝ))
    (ε0 := (73 / 10000000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis5_2_step :
    ‖Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I))‖ ≤ (193 / 1000000 : ℝ) := by
  have hlog := log2_bounds
  have hd : |((1 / 5 : ℝ) * Real.log 2) / 16 - (433 / 50000 : ℝ)| ≤ (11 / 2500000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (433 / 50000 : ℝ)) (c0 := (24999 / 25000 : ℝ)) (s0 := (-433 / 50000 : ℝ))
    (c1 := (6249 / 6250 : ℝ)) (s1 := (-433 / 25000 : ℝ)) (c2 := (49969 / 50000 : ℝ)) (s2 := (-3463 / 100000 : ℝ))
    (c3 := (24939 / 25000 : ℝ)) (s3 := (-3461 / 50000 : ℝ)) (c4 := (99033 / 100000 : ℝ)) (s4 := (-1381 / 10000 : ℝ))
    (ε0 := (71 / 10000000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis5_2_1 :
    ‖Complex.exp (-((6 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((13469 / 20000 : ℝ) : ℂ) + ((-73899 / 100000 : ℝ) : ℂ) * I))‖ ≤ (203 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((6 / 5 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((1 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis5_2_0 cis5_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((76913 / 100000 : ℝ) : ℂ) + ((-12779 / 20000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((13469 / 20000 : ℝ) : ℂ) + ((-73899 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_2_2 :
    ‖Complex.exp (-((7 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((7061 / 12500 : ℝ) : ℂ) + ((-16497 / 20000 : ℝ) : ℂ) * I))‖ ≤ (121 / 200000 : ℝ) := by
  have hexp : Complex.exp (-((7 / 5 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((6 / 5 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis5_2_1 cis5_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((13469 / 20000 : ℝ) : ℂ) + ((-73899 / 100000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((7061 / 12500 : ℝ) : ℂ) + ((-16497 / 20000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_2_3 :
    ‖Complex.exp (-((8 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((44551 / 100000 : ℝ) : ℂ) + ((-5593 / 6250 : ℝ) : ℂ) * I))‖ ≤ (403 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((8 / 5 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((7 / 5 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 125000 : ℝ)) cis5_2_2 cis5_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((7061 / 12500 : ℝ) : ℂ) + ((-16497 / 20000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((44551 / 100000 : ℝ) : ℂ) + ((-5593 / 6250 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_2_4 :
    ‖Complex.exp (-((9 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((15881 / 50000 : ℝ) : ℂ) + ((-3791 / 4000 : ℝ) : ℂ) * I))‖ ≤ (1003 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((9 / 5 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((8 / 5 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 1000000 : ℝ)) cis5_2_3 cis5_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((44551 / 100000 : ℝ) : ℂ) + ((-5593 / 6250 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((15881 / 50000 : ℝ) : ℂ) + ((-3791 / 4000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_2_5 :
    ‖Complex.exp (-((2 : ℝ) * Real.log 2 : ℝ) * I) - ((((9183 / 50000 : ℝ) : ℂ) + ((-19649 / 20000 : ℝ) : ℂ) * I))‖ ≤ (601 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((2 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((9 / 5 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis5_2_4 cis5_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((15881 / 50000 : ℝ) : ℂ) + ((-3791 / 4000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((9183 / 50000 : ℝ) : ℂ) + ((-19649 / 20000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_2_6 :
    ‖Complex.exp (-((11 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((4621 / 100000 : ℝ) : ℂ) + ((-99831 / 100000 : ℝ) : ℂ) * I))‖ ≤ (1401 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((11 / 5 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((2 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis5_2_5 cis5_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((9183 / 50000 : ℝ) : ℂ) + ((-19649 / 20000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((4621 / 100000 : ℝ) : ℂ) + ((-99831 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_2_7 :
    ‖Complex.exp (-((12 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((-921 / 10000 : ℝ) : ℂ) + ((-6219 / 6250 : ℝ) : ℂ) * I))‖ ≤ (1 / 625 : ℝ) := by
  have hexp : Complex.exp (-((12 / 5 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((11 / 5 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis5_2_6 cis5_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((4621 / 100000 : ℝ) : ℂ) + ((-99831 / 100000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((-921 / 10000 : ℝ) : ℂ) + ((-6219 / 6250 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_2_8 :
    ‖Complex.exp (-((13 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((-11431 / 50000 : ℝ) : ℂ) + ((-9727 / 10000 : ℝ) : ℂ) * I))‖ ≤ (1799 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((13 / 5 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((12 / 5 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis5_2_7 cis5_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-921 / 10000 : ℝ) : ℂ) + ((-6219 / 6250 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((-11431 / 50000 : ℝ) : ℂ) + ((-9727 / 10000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_2_9 :
    ‖Complex.exp (-((14 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((-18037 / 50000 : ℝ) : ℂ) + ((-23293 / 25000 : ℝ) : ℂ) * I))‖ ≤ (399 / 200000 : ℝ) := by
  have hexp : Complex.exp (-((14 / 5 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((13 / 5 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 1000000 : ℝ)) cis5_2_8 cis5_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-11431 / 50000 : ℝ) : ℂ) + ((-9727 / 10000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((-18037 / 50000 : ℝ) : ℂ) + ((-23293 / 25000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_2_10 :
    ‖Complex.exp (-((3 : ℝ) * Real.log 2 : ℝ) * I) - ((((-3037 / 6250 : ℝ) : ℂ) + ((-87289 / 100000 : ℝ) : ℂ) * I))‖ ≤ (2193 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((3 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((14 / 5 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cis5_2_9 cis5_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-18037 / 50000 : ℝ) : ℂ) + ((-23293 / 25000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((-3037 / 6250 : ℝ) : ℂ) + ((-87289 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_2_11 :
    ‖Complex.exp (-((16 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((-60177 / 100000 : ℝ) : ℂ) + ((-39867 / 50000 : ℝ) : ℂ) * I))‖ ≤ (2393 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((16 / 5 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((3 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis5_2_10 cis5_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-3037 / 6250 : ℝ) : ℂ) + ((-87289 / 100000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((-60177 / 100000 : ℝ) : ℂ) + ((-39867 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_2_12 :
    ‖Complex.exp (-((17 / 5 : ℝ) * Real.log 2 : ℝ) * I) - ((((-35303 / 50000 : ℝ) : ℂ) + ((-70653 / 100000 : ℝ) : ℂ) * I))‖ ≤ (519 / 200000 : ℝ) := by
  have hexp : Complex.exp (-((17 / 5 : ℝ) * Real.log 2 : ℝ) * I) =
      Complex.exp (-((16 / 5 : ℝ) * Real.log 2 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (9 / 1000000 : ℝ)) cis5_2_11 cis5_2_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-60177 / 100000 : ℝ) : ℂ) + ((-39867 / 50000 : ℝ) : ℂ) * I)) * ((((99033 / 100000 : ℝ) : ℂ) + ((-1381 / 10000 : ℝ) : ℂ) * I)) - ((((-35303 / 50000 : ℝ) : ℂ) + ((-70653 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_3_0 :
    ‖Complex.exp (-((1 : ℝ) * Real.log 3 : ℝ) * I) - ((((1137 / 2500 : ℝ) : ℂ) + ((-89057 / 100000 : ℝ) : ℂ) * I))‖ ≤ (133 / 500000 : ℝ) := by
  have hlog := log3_bounds
  have hd : |((1 : ℝ) * Real.log 3) / 16 - (3433 / 50000 : ℝ)| ≤ (17 / 5000000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (3433 / 50000 : ℝ)) (c0 := (24941 / 25000 : ℝ)) (s0 := (-6861 / 100000 : ℝ))
    (c1 := (49529 / 50000 : ℝ)) (s1 := (-1369 / 10000 : ℝ)) (c2 := (96251 / 100000 : ℝ)) (s2 := (-13561 / 50000 : ℝ))
    (c3 := (85287 / 100000 : ℝ)) (s3 := (-5221 / 10000 : ℝ)) (c4 := (1137 / 2500 : ℝ)) (s4 := (-89057 / 100000 : ℝ))
    (ε0 := (23 / 2000000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis5_3_step :
    ‖Complex.exp (-((1 / 5 : ℝ) * Real.log 3 : ℝ) * I) - ((((24397 / 25000 : ℝ) : ℂ) + ((-21793 / 100000 : ℝ) : ℂ) * I))‖ ≤ (13 / 62500 : ℝ) := by
  have hlog := log3_bounds
  have hd : |((1 / 5 : ℝ) * Real.log 3) / 16 - (1373 / 100000 : ℝ)| ≤ (27 / 10000000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (1373 / 100000 : ℝ)) (c0 := (9999 / 10000 : ℝ)) (s0 := (-1373 / 100000 : ℝ))
    (c1 := (99961 / 100000 : ℝ)) (s1 := (-1373 / 50000 : ℝ)) (c2 := (99847 / 100000 : ℝ)) (s2 := (-549 / 10000 : ℝ))
    (c3 := (99393 / 100000 : ℝ)) (s3 := (-10963 / 100000 : ℝ)) (c4 := (24397 / 25000 : ℝ)) (s4 := (-21793 / 100000 : ℝ))
    (ε0 := (89 / 10000000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis5_3_1 :
    ‖Complex.exp (-((6 / 5 : ℝ) * Real.log 3 : ℝ) * I) - ((((999 / 4000 : ℝ) : ℂ) + ((-4841 / 5000 : ℝ) : ℂ) * I))‖ ≤ (3 / 6250 : ℝ) := by
  have hexp : Complex.exp (-((6 / 5 : ℝ) * Real.log 3 : ℝ) * I) =
      Complex.exp (-((1 : ℝ) * Real.log 3 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 3 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis5_3_0 cis5_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((1137 / 2500 : ℝ) : ℂ) + ((-89057 / 100000 : ℝ) : ℂ) * I)) * ((((24397 / 25000 : ℝ) : ℂ) + ((-21793 / 100000 : ℝ) : ℂ) * I)) - ((((999 / 4000 : ℝ) : ℂ) + ((-4841 / 5000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_3_2 :
    ‖Complex.exp (-((7 / 5 : ℝ) * Real.log 3 : ℝ) * I) - ((((3273 / 100000 : ℝ) : ℂ) + ((-12491 / 12500 : ℝ) : ℂ) * I))‖ ≤ (697 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((7 / 5 : ℝ) * Real.log 3 : ℝ) * I) =
      Complex.exp (-((6 / 5 : ℝ) * Real.log 3 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 3 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (9 / 1000000 : ℝ)) cis5_3_1 cis5_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((999 / 4000 : ℝ) : ℂ) + ((-4841 / 5000 : ℝ) : ℂ) * I)) * ((((24397 / 25000 : ℝ) : ℂ) + ((-21793 / 100000 : ℝ) : ℂ) * I)) - ((((3273 / 100000 : ℝ) : ℂ) + ((-12491 / 12500 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_3_3 :
    ‖Complex.exp (-((8 / 5 : ℝ) * Real.log 3 : ℝ) * I) - ((((-18583 / 100000 : ℝ) : ℂ) + ((-98231 / 100000 : ℝ) : ℂ) * I))‖ ≤ (227 / 250000 : ℝ) := by
  have hexp : Complex.exp (-((8 / 5 : ℝ) * Real.log 3 : ℝ) * I) =
      Complex.exp (-((7 / 5 : ℝ) * Real.log 3 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 3 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 1000000 : ℝ)) cis5_3_2 cis5_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((3273 / 100000 : ℝ) : ℂ) + ((-12491 / 12500 : ℝ) : ℂ) * I)) * ((((24397 / 25000 : ℝ) : ℂ) + ((-21793 / 100000 : ℝ) : ℂ) * I)) - ((((-18583 / 100000 : ℝ) : ℂ) + ((-98231 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_3_4 :
    ‖Complex.exp (-((9 / 5 : ℝ) * Real.log 3 : ℝ) * I) - ((((-19771 / 50000 : ℝ) : ℂ) + ((-22953 / 25000 : ℝ) : ℂ) * I))‖ ≤ (7 / 6250 : ℝ) := by
  have hexp : Complex.exp (-((9 / 5 : ℝ) * Real.log 3 : ℝ) * I) =
      Complex.exp (-((8 / 5 : ℝ) * Real.log 3 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 3 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis5_3_3 cis5_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-18583 / 100000 : ℝ) : ℂ) + ((-98231 / 100000 : ℝ) : ℂ) * I)) * ((((24397 / 25000 : ℝ) : ℂ) + ((-21793 / 100000 : ℝ) : ℂ) * I)) - ((((-19771 / 50000 : ℝ) : ℂ) + ((-22953 / 25000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_3_5 :
    ‖Complex.exp (-((2 : ℝ) * Real.log 3 : ℝ) * I) - ((((-58597 / 100000 : ℝ) : ℂ) + ((-4049 / 5000 : ℝ) : ℂ) * I))‖ ≤ (1331 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((2 : ℝ) * Real.log 3 : ℝ) * I) =
      Complex.exp (-((9 / 5 : ℝ) * Real.log 3 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 3 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 1000000 : ℝ)) cis5_3_4 cis5_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-19771 / 50000 : ℝ) : ℂ) + ((-22953 / 25000 : ℝ) : ℂ) * I)) * ((((24397 / 25000 : ℝ) : ℂ) + ((-21793 / 100000 : ℝ) : ℂ) * I)) - ((((-58597 / 100000 : ℝ) : ℂ) + ((-4049 / 5000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_3_6 :
    ‖Complex.exp (-((11 / 5 : ℝ) * Real.log 3 : ℝ) * I) - ((((-4677 / 6250 : ℝ) : ℂ) + ((-66257 / 100000 : ℝ) : ℂ) * I))‖ ≤ (773 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((11 / 5 : ℝ) * Real.log 3 : ℝ) * I) =
      Complex.exp (-((2 : ℝ) * Real.log 3 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 3 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis5_3_5 cis5_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-58597 / 100000 : ℝ) : ℂ) + ((-4049 / 5000 : ℝ) : ℂ) * I)) * ((((24397 / 25000 : ℝ) : ℂ) + ((-21793 / 100000 : ℝ) : ℂ) * I)) - ((((-4677 / 6250 : ℝ) : ℂ) + ((-66257 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_3_7 :
    ‖Complex.exp (-((12 / 5 : ℝ) * Real.log 3 : ℝ) * I) - ((((-43733 / 50000 : ℝ) : ℂ) + ((-48351 / 100000 : ℝ) : ℂ) * I))‖ ≤ (1761 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((12 / 5 : ℝ) * Real.log 3 : ℝ) * I) =
      Complex.exp (-((11 / 5 : ℝ) * Real.log 3 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 3 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis5_3_6 cis5_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-4677 / 6250 : ℝ) : ℂ) + ((-66257 / 100000 : ℝ) : ℂ) * I)) * ((((24397 / 25000 : ℝ) : ℂ) + ((-21793 / 100000 : ℝ) : ℂ) * I)) - ((((-43733 / 50000 : ℝ) : ℂ) + ((-48351 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_3_8 :
    ‖Complex.exp (-((13 / 5 : ℝ) * Real.log 3 : ℝ) * I) - ((((-95893 / 100000 : ℝ) : ℂ) + ((-28123 / 100000 : ℝ) : ℂ) * I))‖ ≤ (1977 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((13 / 5 : ℝ) * Real.log 3 : ℝ) * I) =
      Complex.exp (-((12 / 5 : ℝ) * Real.log 3 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 3 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 125000 : ℝ)) cis5_3_7 cis5_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-43733 / 50000 : ℝ) : ℂ) + ((-48351 / 100000 : ℝ) : ℂ) * I)) * ((((24397 / 25000 : ℝ) : ℂ) + ((-21793 / 100000 : ℝ) : ℂ) * I)) - ((((-95893 / 100000 : ℝ) : ℂ) + ((-28123 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_3_9 :
    ‖Complex.exp (-((14 / 5 : ℝ) * Real.log 3 : ℝ) * I) - ((((-99709 / 100000 : ℝ) : ℂ) + ((-6547 / 100000 : ℝ) : ℂ) * I))‖ ≤ (2189 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((14 / 5 : ℝ) * Real.log 3 : ℝ) * I) =
      Complex.exp (-((13 / 5 : ℝ) * Real.log 3 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 3 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis5_3_8 cis5_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-95893 / 100000 : ℝ) : ℂ) + ((-28123 / 100000 : ℝ) : ℂ) * I)) * ((((24397 / 25000 : ℝ) : ℂ) + ((-21793 / 100000 : ℝ) : ℂ) * I)) - ((((-99709 / 100000 : ℝ) : ℂ) + ((-6547 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_3_10 :
    ‖Complex.exp (-((3 : ℝ) * Real.log 3 : ℝ) * I) - ((((-98731 / 100000 : ℝ) : ℂ) + ((767 / 5000 : ℝ) : ℂ) * I))‖ ≤ (601 / 250000 : ℝ) := by
  have hexp : Complex.exp (-((3 : ℝ) * Real.log 3 : ℝ) * I) =
      Complex.exp (-((14 / 5 : ℝ) * Real.log 3 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 3 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis5_3_9 cis5_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-99709 / 100000 : ℝ) : ℂ) + ((-6547 / 100000 : ℝ) : ℂ) * I)) * ((((24397 / 25000 : ℝ) : ℂ) + ((-21793 / 100000 : ℝ) : ℂ) * I)) - ((((-98731 / 100000 : ℝ) : ℂ) + ((767 / 5000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_3_11 :
    ‖Complex.exp (-((16 / 5 : ℝ) * Real.log 3 : ℝ) * I) - ((((-93007 / 100000 : ℝ) : ℂ) + ((18243 / 50000 : ℝ) : ℂ) * I))‖ ≤ (2621 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((16 / 5 : ℝ) * Real.log 3 : ℝ) * I) =
      Complex.exp (-((3 : ℝ) * Real.log 3 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 3 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (9 / 1000000 : ℝ)) cis5_3_10 cis5_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-98731 / 100000 : ℝ) : ℂ) + ((767 / 5000 : ℝ) : ℂ) * I)) * ((((24397 / 25000 : ℝ) : ℂ) + ((-21793 / 100000 : ℝ) : ℂ) * I)) - ((((-93007 / 100000 : ℝ) : ℂ) + ((18243 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_3_12 :
    ‖Complex.exp (-((17 / 5 : ℝ) * Real.log 3 : ℝ) * I) - ((((-20703 / 25000 : ℝ) : ℂ) + ((447 / 800 : ℝ) : ℂ) * I))‖ ≤ (2833 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((17 / 5 : ℝ) * Real.log 3 : ℝ) * I) =
      Complex.exp (-((16 / 5 : ℝ) * Real.log 3 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 3 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis5_3_11 cis5_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-93007 / 100000 : ℝ) : ℂ) + ((18243 / 50000 : ℝ) : ℂ) * I)) * ((((24397 / 25000 : ℝ) : ℂ) + ((-21793 / 100000 : ℝ) : ℂ) * I)) - ((((-20703 / 25000 : ℝ) : ℂ) + ((447 / 800 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_4_0 :
    ‖Complex.exp (-((1 : ℝ) * Real.log 4 : ℝ) * I) - ((((18351 / 100000 : ℝ) : ℂ) + ((-98291 / 100000 : ℝ) : ℂ) * I))‖ ≤ (3 / 10000 : ℝ) := by
  have hlog := log4_bounds
  have hd : |((1 : ℝ) * Real.log 4) / 16 - (1083 / 12500 : ℝ)| ≤ (7 / 2000000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (1083 / 12500 : ℝ)) (c0 := (12453 / 12500 : ℝ)) (s0 := (-8653 / 100000 : ℝ))
    (c1 := (98501 / 100000 : ℝ)) (s1 := (-17241 / 100000 : ℝ)) (c2 := (23513 / 25000 : ℝ)) (s2 := (-6793 / 20000 : ℝ))
    (c3 := (38461 / 50000 : ℝ)) (s3 := (-6389 / 10000 : ℝ)) (c4 := (18351 / 100000 : ℝ)) (s4 := (-98291 / 100000 : ℝ))
    (ε0 := (149 / 10000000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis5_4_step :
    ‖Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I))‖ ≤ (51 / 200000 : ℝ) := by
  have hlog := log4_bounds
  have hd : |((1 / 5 : ℝ) * Real.log 4) / 16 - (1733 / 100000 : ℝ)| ≤ (7 / 5000000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (1733 / 100000 : ℝ)) (c0 := (6249 / 6250 : ℝ)) (s0 := (-1733 / 100000 : ℝ))
    (c1 := (49969 / 50000 : ℝ)) (s1 := (-693 / 20000 : ℝ)) (c2 := (24939 / 25000 : ℝ)) (s2 := (-3463 / 50000 : ℝ))
    (c3 := (99033 / 100000 : ℝ)) (s3 := (-6909 / 50000 : ℝ)) (c4 := (48083 / 50000 : ℝ)) (s4 := (-27369 / 100000 : ℝ))
    (ε0 := (61 / 5000000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis5_4_1 :
    ‖Complex.exp (-((6 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((-4627 / 50000 : ℝ) : ℂ) + ((-19909 / 20000 : ℝ) : ℂ) * I))‖ ≤ (557 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((6 / 5 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((1 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 500000 : ℝ)) cis5_4_0 cis5_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((18351 / 100000 : ℝ) : ℂ) + ((-98291 / 100000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((-4627 / 50000 : ℝ) : ℂ) + ((-19909 / 20000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_4_2 :
    ‖Complex.exp (-((7 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((-2259 / 6250 : ℝ) : ℂ) + ((-23299 / 25000 : ℝ) : ℂ) * I))‖ ≤ (819 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((7 / 5 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((6 / 5 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis5_4_1 cis5_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-4627 / 50000 : ℝ) : ℂ) + ((-19909 / 20000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((-2259 / 6250 : ℝ) : ℂ) + ((-23299 / 25000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_4_3 :
    ‖Complex.exp (-((8 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((-12053 / 20000 : ℝ) : ℂ) + ((-79731 / 100000 : ℝ) : ℂ) * I))‖ ≤ (1079 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((8 / 5 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((7 / 5 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cis5_4_2 cis5_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-2259 / 6250 : ℝ) : ℂ) + ((-23299 / 25000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((-12053 / 20000 : ℝ) : ℂ) + ((-79731 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_4_4 :
    ‖Complex.exp (-((9 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((-2493 / 3125 : ℝ) : ℂ) + ((-3009 / 5000 : ℝ) : ℂ) * I))‖ ≤ (1337 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((9 / 5 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((8 / 5 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 1000000 : ℝ)) cis5_4_3 cis5_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-12053 / 20000 : ℝ) : ℂ) + ((-79731 / 100000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((-2493 / 3125 : ℝ) : ℂ) + ((-3009 / 5000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_4_5 :
    ‖Complex.exp (-((2 : ℝ) * Real.log 4 : ℝ) * I) - ((((-23297 / 25000 : ℝ) : ℂ) + ((-36039 / 100000 : ℝ) : ℂ) * I))‖ ≤ (319 / 200000 : ℝ) := by
  have hexp : Complex.exp (-((2 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((9 / 5 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 1000000 : ℝ)) cis5_4_4 cis5_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-2493 / 3125 : ℝ) : ℂ) + ((-3009 / 5000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((-23297 / 25000 : ℝ) : ℂ) + ((-36039 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_4_6 :
    ‖Complex.exp (-((11 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((-99479 / 100000 : ℝ) : ℂ) + ((-9153 / 100000 : ℝ) : ℂ) * I))‖ ≤ (1857 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((11 / 5 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((2 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis5_4_5 cis5_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-23297 / 25000 : ℝ) : ℂ) + ((-36039 / 100000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((-99479 / 100000 : ℝ) : ℂ) + ((-9153 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_4_7 :
    ‖Complex.exp (-((12 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((-9817 / 10000 : ℝ) : ℂ) + ((2303 / 12500 : ℝ) : ℂ) * I))‖ ≤ (529 / 250000 : ℝ) := by
  have hexp : Complex.exp (-((12 / 5 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((11 / 5 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis5_4_6 cis5_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-99479 / 100000 : ℝ) : ℂ) + ((-9153 / 100000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((-9817 / 10000 : ℝ) : ℂ) + ((2303 / 12500 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_4_8 :
    ‖Complex.exp (-((13 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((-22341 / 25000 : ℝ) : ℂ) + ((22293 / 50000 : ℝ) : ℂ) * I))‖ ≤ (2377 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((13 / 5 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((12 / 5 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis5_4_7 cis5_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-9817 / 10000 : ℝ) : ℂ) + ((2303 / 12500 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((-22341 / 25000 : ℝ) : ℂ) + ((22293 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_4_9 :
    ‖Complex.exp (-((14 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((-14747 / 20000 : ℝ) : ℂ) + ((13467 / 20000 : ℝ) : ℂ) * I))‖ ≤ (2637 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((14 / 5 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((13 / 5 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cis5_4_8 cis5_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-22341 / 25000 : ℝ) : ℂ) + ((22293 / 50000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((-14747 / 20000 : ℝ) : ℂ) + ((13467 / 20000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_4_10 :
    ‖Complex.exp (-((3 : ℝ) * Real.log 4 : ℝ) * I) - ((((-52479 / 100000 : ℝ) : ℂ) + ((42467 / 50000 : ℝ) : ℂ) * I))‖ ≤ (1447 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((3 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((14 / 5 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 500000 : ℝ)) cis5_4_9 cis5_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-14747 / 20000 : ℝ) : ℂ) + ((13467 / 20000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((-52479 / 100000 : ℝ) : ℂ) + ((42467 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_4_11 :
    ‖Complex.exp (-((16 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((-27221 / 100000 : ℝ) : ℂ) + ((96041 / 100000 : ℝ) : ℂ) * I))‖ ≤ (3157 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((16 / 5 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((3 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 125000 : ℝ)) cis5_4_10 cis5_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-52479 / 100000 : ℝ) : ℂ) + ((42467 / 50000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((-27221 / 100000 : ℝ) : ℂ) + ((96041 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_4_12 :
    ‖Complex.exp (-((17 / 5 : ℝ) * Real.log 4 : ℝ) * I) - ((((27 / 25000 : ℝ) : ℂ) + ((99809 / 100000 : ℝ) : ℂ) * I))‖ ≤ (683 / 200000 : ℝ) := by
  have hexp : Complex.exp (-((17 / 5 : ℝ) * Real.log 4 : ℝ) * I) =
      Complex.exp (-((16 / 5 : ℝ) * Real.log 4 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 4 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 1000000 : ℝ)) cis5_4_11 cis5_4_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-27221 / 100000 : ℝ) : ℂ) + ((96041 / 100000 : ℝ) : ℂ) * I)) * ((((48083 / 50000 : ℝ) : ℂ) + ((-27369 / 100000 : ℝ) : ℂ) * I)) - ((((27 / 25000 : ℝ) : ℂ) + ((99809 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_6_0 :
    ‖Complex.exp (-((1 : ℝ) * Real.log 6 : ℝ) * I) - ((((-4383 / 20000 : ℝ) : ℂ) + ((-97559 / 100000 : ℝ) : ℂ) * I))‖ ≤ (17 / 50000 : ℝ) := by
  have hlog := log6_bounds
  have hd : |((1 : ℝ) * Real.log 6) / 16 - (5599 / 50000 : ℝ)| ≤ (13 / 2500000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (5599 / 50000 : ℝ)) (c0 := (99373 / 100000 : ℝ)) (s0 := (-447 / 4000 : ℝ))
    (c1 := (97501 / 100000 : ℝ)) (s1 := (-2221 / 10000 : ℝ)) (c2 := (22533 / 25000 : ℝ)) (s2 := (-4331 / 10000 : ℝ))
    (c3 := (781 / 1250 : ℝ)) (s3 := (-9759 / 12500 : ℝ)) (c4 := (-4383 / 20000 : ℝ)) (s4 := (-97559 / 100000 : ℝ))
    (ε0 := (179 / 10000000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis5_6_step :
    ‖Complex.exp (-((1 / 5 : ℝ) * Real.log 6 : ℝ) * I) - ((((9363 / 10000 : ℝ) : ℂ) + ((-17539 / 50000 : ℝ) : ℂ) * I))‖ ≤ (299 / 1000000 : ℝ) := by
  have hlog := log6_bounds
  have hd : |((1 / 5 : ℝ) * Real.log 6) / 16 - (14 / 625 : ℝ)| ≤ (31 / 10000000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (14 / 625 : ℝ)) (c0 := (49987 / 50000 : ℝ)) (s0 := (-14 / 625 : ℝ))
    (c1 := (49949 / 50000 : ℝ)) (s1 := (-4479 / 100000 : ℝ)) (c2 := (19919 / 20000 : ℝ)) (s2 := (-8949 / 100000 : ℝ))
    (c3 := (98391 / 100000 : ℝ)) (s3 := (-8913 / 50000 : ℝ)) (c4 := (9363 / 10000 : ℝ)) (s4 := (-17539 / 50000 : ℝ))
    (ε0 := (71 / 5000000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis5_6_1 :
    ‖Complex.exp (-((6 / 5 : ℝ) * Real.log 6 : ℝ) * I) - ((((-54741 / 100000 : ℝ) : ℂ) + ((-83657 / 100000 : ℝ) : ℂ) * I))‖ ≤ (643 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((6 / 5 : ℝ) * Real.log 6 : ℝ) * I) =
      Complex.exp (-((1 : ℝ) * Real.log 6 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 6 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis5_6_0 cis5_6_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-4383 / 20000 : ℝ) : ℂ) + ((-97559 / 100000 : ℝ) : ℂ) * I)) * ((((9363 / 10000 : ℝ) : ℂ) + ((-17539 / 50000 : ℝ) : ℂ) * I)) - ((((-54741 / 100000 : ℝ) : ℂ) + ((-83657 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_6_2 :
    ‖Complex.exp (-((7 / 5 : ℝ) * Real.log 6 : ℝ) * I) - ((((-80599 / 100000 : ℝ) : ℂ) + ((-29563 / 50000 : ℝ) : ℂ) * I))‖ ≤ (189 / 200000 : ℝ) := by
  have hexp : Complex.exp (-((7 / 5 : ℝ) * Real.log 6 : ℝ) * I) =
      Complex.exp (-((6 / 5 : ℝ) * Real.log 6 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 6 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 1000000 : ℝ)) cis5_6_1 cis5_6_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-54741 / 100000 : ℝ) : ℂ) + ((-83657 / 100000 : ℝ) : ℂ) * I)) * ((((9363 / 10000 : ℝ) : ℂ) + ((-17539 / 50000 : ℝ) : ℂ) * I)) - ((((-80599 / 100000 : ℝ) : ℂ) + ((-29563 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_6_3 :
    ‖Complex.exp (-((8 / 5 : ℝ) * Real.log 6 : ℝ) * I) - ((((-19241 / 20000 : ℝ) : ℂ) + ((-27087 / 100000 : ℝ) : ℂ) * I))‖ ≤ (1247 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((8 / 5 : ℝ) * Real.log 6 : ℝ) * I) =
      Complex.exp (-((7 / 5 : ℝ) * Real.log 6 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 6 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 1000000 : ℝ)) cis5_6_2 cis5_6_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-80599 / 100000 : ℝ) : ℂ) + ((-29563 / 50000 : ℝ) : ℂ) * I)) * ((((9363 / 10000 : ℝ) : ℂ) + ((-17539 / 50000 : ℝ) : ℂ) * I)) - ((((-19241 / 20000 : ℝ) : ℂ) + ((-27087 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_6_4 :
    ‖Complex.exp (-((9 / 5 : ℝ) * Real.log 6 : ℝ) * I) - ((((-49789 / 50000 : ℝ) : ℂ) + ((1677 / 20000 : ℝ) : ℂ) * I))‖ ≤ (97 / 62500 : ℝ) := by
  have hexp : Complex.exp (-((9 / 5 : ℝ) * Real.log 6 : ℝ) * I) =
      Complex.exp (-((8 / 5 : ℝ) * Real.log 6 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 6 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis5_6_3 cis5_6_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-19241 / 20000 : ℝ) : ℂ) + ((-27087 / 100000 : ℝ) : ℂ) * I)) * ((((9363 / 10000 : ℝ) : ℂ) + ((-17539 / 50000 : ℝ) : ℂ) * I)) - ((((-49789 / 50000 : ℝ) : ℂ) + ((1677 / 20000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_6_5 :
    ‖Complex.exp (-((2 : ℝ) * Real.log 6 : ℝ) * I) - ((((-45147 / 50000 : ℝ) : ℂ) + ((42781 / 100000 : ℝ) : ℂ) * I))‖ ≤ (1857 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((2 : ℝ) * Real.log 6 : ℝ) * I) =
      Complex.exp (-((9 / 5 : ℝ) * Real.log 6 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 6 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis5_6_4 cis5_6_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-49789 / 50000 : ℝ) : ℂ) + ((1677 / 20000 : ℝ) : ℂ) * I)) * ((((9363 / 10000 : ℝ) : ℂ) + ((-17539 / 50000 : ℝ) : ℂ) * I)) - ((((-45147 / 50000 : ℝ) : ℂ) + ((42781 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_6_6 :
    ‖Complex.exp (-((11 / 5 : ℝ) * Real.log 6 : ℝ) * I) - ((((-2173 / 3125 : ℝ) : ℂ) + ((71729 / 100000 : ℝ) : ℂ) * I))‖ ≤ (2163 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((11 / 5 : ℝ) * Real.log 6 : ℝ) * I) =
      Complex.exp (-((2 : ℝ) * Real.log 6 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 6 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis5_6_5 cis5_6_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-45147 / 50000 : ℝ) : ℂ) + ((42781 / 100000 : ℝ) : ℂ) * I)) * ((((9363 / 10000 : ℝ) : ℂ) + ((-17539 / 50000 : ℝ) : ℂ) * I)) - ((((-2173 / 3125 : ℝ) : ℂ) + ((71729 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_6_7 :
    ‖Complex.exp (-((12 / 5 : ℝ) * Real.log 6 : ℝ) * I) - ((((-7989 / 20000 : ℝ) : ℂ) + ((2861 / 3125 : ℝ) : ℂ) * I))‖ ≤ (247 / 100000 : ℝ) := by
  have hexp : Complex.exp (-((12 / 5 : ℝ) * Real.log 6 : ℝ) * I) =
      Complex.exp (-((11 / 5 : ℝ) * Real.log 6 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 6 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 125000 : ℝ)) cis5_6_6 cis5_6_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-2173 / 3125 : ℝ) : ℂ) + ((71729 / 100000 : ℝ) : ℂ) * I)) * ((((9363 / 10000 : ℝ) : ℂ) + ((-17539 / 50000 : ℝ) : ℂ) * I)) - ((((-7989 / 20000 : ℝ) : ℂ) + ((2861 / 3125 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_6_8 :
    ‖Complex.exp (-((13 / 5 : ℝ) * Real.log 6 : ℝ) * I) - ((((-2643 / 50000 : ℝ) : ℂ) + ((24933 / 25000 : ℝ) : ℂ) * I))‖ ≤ (2771 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((13 / 5 : ℝ) * Real.log 6 : ℝ) * I) =
      Complex.exp (-((12 / 5 : ℝ) * Real.log 6 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 6 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 500000 : ℝ)) cis5_6_7 cis5_6_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-7989 / 20000 : ℝ) : ℂ) + ((2861 / 3125 : ℝ) : ℂ) * I)) * ((((9363 / 10000 : ℝ) : ℂ) + ((-17539 / 50000 : ℝ) : ℂ) * I)) - ((((-2643 / 50000 : ℝ) : ℂ) + ((24933 / 25000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_6_9 :
    ‖Complex.exp (-((14 / 5 : ℝ) * Real.log 6 : ℝ) * I) - ((((6007 / 20000 : ℝ) : ℂ) + ((95233 / 100000 : ℝ) : ℂ) * I))‖ ≤ (769 / 250000 : ℝ) := by
  have hexp : Complex.exp (-((14 / 5 : ℝ) * Real.log 6 : ℝ) * I) =
      Complex.exp (-((13 / 5 : ℝ) * Real.log 6 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 6 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis5_6_8 cis5_6_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-2643 / 50000 : ℝ) : ℂ) + ((24933 / 25000 : ℝ) : ℂ) * I)) * ((((9363 / 10000 : ℝ) : ℂ) + ((-17539 / 50000 : ℝ) : ℂ) * I)) - ((((6007 / 20000 : ℝ) : ℂ) + ((95233 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_6_10 :
    ‖Complex.exp (-((3 : ℝ) * Real.log 6 : ℝ) * I) - ((((7691 / 12500 : ℝ) : ℂ) + ((78631 / 100000 : ℝ) : ℂ) * I))‖ ≤ (169 / 50000 : ℝ) := by
  have hexp : Complex.exp (-((3 : ℝ) * Real.log 6 : ℝ) * I) =
      Complex.exp (-((14 / 5 : ℝ) * Real.log 6 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 6 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cis5_6_9 cis5_6_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((6007 / 20000 : ℝ) : ℂ) + ((95233 / 100000 : ℝ) : ℂ) * I)) * ((((9363 / 10000 : ℝ) : ℂ) + ((-17539 / 50000 : ℝ) : ℂ) * I)) - ((((7691 / 12500 : ℝ) : ℂ) + ((78631 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_6_11 :
    ‖Complex.exp (-((16 / 5 : ℝ) * Real.log 6 : ℝ) * I) - ((((85191 / 100000 : ℝ) : ℂ) + ((52039 / 100000 : ℝ) : ℂ) * I))‖ ≤ (737 / 200000 : ℝ) := by
  have hexp : Complex.exp (-((16 / 5 : ℝ) * Real.log 6 : ℝ) * I) =
      Complex.exp (-((3 : ℝ) * Real.log 6 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 6 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis5_6_10 cis5_6_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((7691 / 12500 : ℝ) : ℂ) + ((78631 / 100000 : ℝ) : ℂ) * I)) * ((((9363 / 10000 : ℝ) : ℂ) + ((-17539 / 50000 : ℝ) : ℂ) * I)) - ((((85191 / 100000 : ℝ) : ℂ) + ((52039 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_6_12 :
    ‖Complex.exp (-((17 / 5 : ℝ) * Real.log 6 : ℝ) * I) - ((((98019 / 100000 : ℝ) : ℂ) + ((18841 / 100000 : ℝ) : ℂ) * I))‖ ≤ (3991 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((17 / 5 : ℝ) * Real.log 6 : ℝ) * I) =
      Complex.exp (-((16 / 5 : ℝ) * Real.log 6 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 6 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis5_6_11 cis5_6_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((85191 / 100000 : ℝ) : ℂ) + ((52039 / 100000 : ℝ) : ℂ) * I)) * ((((9363 / 10000 : ℝ) : ℂ) + ((-17539 / 50000 : ℝ) : ℂ) * I)) - ((((98019 / 100000 : ℝ) : ℂ) + ((18841 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_7_0 :
    ‖Complex.exp (-((1 : ℝ) * Real.log 7 : ℝ) * I) - ((((-36631 / 100000 : ℝ) : ℂ) + ((-93027 / 100000 : ℝ) : ℂ) * I))‖ ≤ (377 / 1000000 : ℝ) := by
  have hlog := log7_bounds
  have hd : |((1 : ℝ) * Real.log 7) / 16 - (6081 / 50000 : ℝ)| ≤ (9 / 10000000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (6081 / 50000 : ℝ)) (c0 := (4963 / 5000 : ℝ)) (s0 := (-3033 / 25000 : ℝ))
    (c1 := (48527 / 50000 : ℝ)) (s1 := (-6021 / 25000 : ℝ)) (c2 := (44197 / 50000 : ℝ)) (s2 := (-46749 / 100000 : ℝ))
    (c3 := (1407 / 2500 : ℝ)) (s3 := (-82647 / 100000 : ℝ)) (c4 := (-36631 / 100000 : ℝ)) (s4 := (-93027 / 100000 : ℝ))
    (ε0 := (171 / 10000000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis5_7_step :
    ‖Complex.exp (-((1 / 5 : ℝ) * Real.log 7 : ℝ) * I) - ((((92519 / 100000 : ℝ) : ℂ) + ((-37941 / 100000 : ℝ) : ℂ) * I))‖ ≤ (133 / 500000 : ℝ) := by
  have hlog := log7_bounds
  have hd : |((1 / 5 : ℝ) * Real.log 7) / 16 - (76 / 3125 : ℝ)| ≤ (1 / 250000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (76 / 3125 : ℝ)) (c0 := (9997 / 10000 : ℝ)) (s0 := (-76 / 3125 : ℝ))
    (c1 := (99881 / 100000 : ℝ)) (s1 := (-4863 / 100000 : ℝ)) (c2 := (49763 / 50000 : ℝ)) (s2 := (-4857 / 50000 : ℝ))
    (c3 := (98111 / 100000 : ℝ)) (s3 := (-2417 / 12500 : ℝ)) (c4 := (92519 / 100000 : ℝ)) (s4 := (-37941 / 100000 : ℝ))
    (ε0 := (107 / 10000000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis5_7_1 :
    ‖Complex.exp (-((6 / 5 : ℝ) * Real.log 7 : ℝ) * I) - ((((-34593 / 50000 : ℝ) : ℂ) + ((-72169 / 100000 : ℝ) : ℂ) * I))‖ ≤ (81 / 125000 : ℝ) := by
  have hexp : Complex.exp (-((6 / 5 : ℝ) * Real.log 7 : ℝ) * I) =
      Complex.exp (-((1 : ℝ) * Real.log 7 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 7 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cis5_7_0 cis5_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-36631 / 100000 : ℝ) : ℂ) + ((-93027 / 100000 : ℝ) : ℂ) * I)) * ((((92519 / 100000 : ℝ) : ℂ) + ((-37941 / 100000 : ℝ) : ℂ) * I)) - ((((-34593 / 50000 : ℝ) : ℂ) + ((-72169 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_7_2 :
    ‖Complex.exp (-((7 / 5 : ℝ) * Real.log 7 : ℝ) * I) - ((((-2856 / 3125 : ℝ) : ℂ) + ((-1013 / 2500 : ℝ) : ℂ) * I))‖ ≤ (459 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((7 / 5 : ℝ) * Real.log 7 : ℝ) * I) =
      Complex.exp (-((6 / 5 : ℝ) * Real.log 7 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 7 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis5_7_1 cis5_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-34593 / 50000 : ℝ) : ℂ) + ((-72169 / 100000 : ℝ) : ℂ) * I)) * ((((92519 / 100000 : ℝ) : ℂ) + ((-37941 / 100000 : ℝ) : ℂ) * I)) - ((((-2856 / 3125 : ℝ) : ℂ) + ((-1013 / 2500 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_7_3 :
    ‖Complex.exp (-((8 / 5 : ℝ) * Real.log 7 : ℝ) * I) - ((((-99929 / 100000 : ℝ) : ℂ) + ((-1407 / 50000 : ℝ) : ℂ) * I))‖ ≤ (1191 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((8 / 5 : ℝ) * Real.log 7 : ℝ) * I) =
      Complex.exp (-((7 / 5 : ℝ) * Real.log 7 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 7 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis5_7_2 cis5_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-2856 / 3125 : ℝ) : ℂ) + ((-1013 / 2500 : ℝ) : ℂ) * I)) * ((((92519 / 100000 : ℝ) : ℂ) + ((-37941 / 100000 : ℝ) : ℂ) * I)) - ((((-99929 / 100000 : ℝ) : ℂ) + ((-1407 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_7_4 :
    ‖Complex.exp (-((9 / 5 : ℝ) * Real.log 7 : ℝ) * I) - ((((-93521 / 100000 : ℝ) : ℂ) + ((35311 / 100000 : ℝ) : ℂ) * I))‖ ≤ (731 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((9 / 5 : ℝ) * Real.log 7 : ℝ) * I) =
      Complex.exp (-((8 / 5 : ℝ) * Real.log 7 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 7 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cis5_7_3 cis5_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-99929 / 100000 : ℝ) : ℂ) + ((-1407 / 50000 : ℝ) : ℂ) * I)) * ((((92519 / 100000 : ℝ) : ℂ) + ((-37941 / 100000 : ℝ) : ℂ) * I)) - ((((-93521 / 100000 : ℝ) : ℂ) + ((35311 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_7_5 :
    ‖Complex.exp (-((2 : ℝ) * Real.log 7 : ℝ) * I) - ((((-73127 / 100000 : ℝ) : ℂ) + ((8519 / 12500 : ℝ) : ℂ) * I))‖ ≤ (867 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((2 : ℝ) * Real.log 7 : ℝ) * I) =
      Complex.exp (-((9 / 5 : ℝ) * Real.log 7 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 7 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis5_7_4 cis5_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-93521 / 100000 : ℝ) : ℂ) + ((35311 / 100000 : ℝ) : ℂ) * I)) * ((((92519 / 100000 : ℝ) : ℂ) + ((-37941 / 100000 : ℝ) : ℂ) * I)) - ((((-73127 / 100000 : ℝ) : ℂ) + ((8519 / 12500 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_7_6 :
    ‖Complex.exp (-((11 / 5 : ℝ) * Real.log 7 : ℝ) * I) - ((((-41799 / 100000 : ℝ) : ℂ) + ((90799 / 100000 : ℝ) : ℂ) * I))‖ ≤ (1003 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((11 / 5 : ℝ) * Real.log 7 : ℝ) * I) =
      Complex.exp (-((2 : ℝ) * Real.log 7 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 7 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis5_7_5 cis5_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-73127 / 100000 : ℝ) : ℂ) + ((8519 / 12500 : ℝ) : ℂ) * I)) * ((((92519 / 100000 : ℝ) : ℂ) + ((-37941 / 100000 : ℝ) : ℂ) * I)) - ((((-41799 / 100000 : ℝ) : ℂ) + ((90799 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_7_7 :
    ‖Complex.exp (-((12 / 5 : ℝ) * Real.log 7 : ℝ) * I) - ((((-2111 / 50000 : ℝ) : ℂ) + ((19973 / 20000 : ℝ) : ℂ) * I))‖ ≤ (569 / 250000 : ℝ) := by
  have hexp : Complex.exp (-((12 / 5 : ℝ) * Real.log 7 : ℝ) * I) =
      Complex.exp (-((11 / 5 : ℝ) * Real.log 7 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 7 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis5_7_6 cis5_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-41799 / 100000 : ℝ) : ℂ) + ((90799 / 100000 : ℝ) : ℂ) * I)) * ((((92519 / 100000 : ℝ) : ℂ) + ((-37941 / 100000 : ℝ) : ℂ) * I)) - ((((-2111 / 50000 : ℝ) : ℂ) + ((19973 / 20000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_7_8 :
    ‖Complex.exp (-((13 / 5 : ℝ) * Real.log 7 : ℝ) * I) - ((((1062 / 3125 : ℝ) : ℂ) + ((23499 / 25000 : ℝ) : ℂ) * I))‖ ≤ (2547 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((13 / 5 : ℝ) * Real.log 7 : ℝ) * I) =
      Complex.exp (-((12 / 5 : ℝ) * Real.log 7 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 7 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cis5_7_7 cis5_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-2111 / 50000 : ℝ) : ℂ) + ((19973 / 20000 : ℝ) : ℂ) * I)) * ((((92519 / 100000 : ℝ) : ℂ) + ((-37941 / 100000 : ℝ) : ℂ) * I)) - ((((1062 / 3125 : ℝ) : ℂ) + ((23499 / 25000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_7_9 :
    ‖Complex.exp (-((14 / 5 : ℝ) * Real.log 7 : ℝ) * I) - ((((13421 / 20000 : ℝ) : ℂ) + ((7407 / 10000 : ℝ) : ℂ) * I))‖ ≤ (141 / 50000 : ℝ) := by
  have hexp : Complex.exp (-((14 / 5 : ℝ) * Real.log 7 : ℝ) * I) =
      Complex.exp (-((13 / 5 : ℝ) * Real.log 7 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 7 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis5_7_8 cis5_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((1062 / 3125 : ℝ) : ℂ) + ((23499 / 25000 : ℝ) : ℂ) * I)) * ((((92519 / 100000 : ℝ) : ℂ) + ((-37941 / 100000 : ℝ) : ℂ) * I)) - ((((13421 / 20000 : ℝ) : ℂ) + ((7407 / 10000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_7_10 :
    ‖Complex.exp (-((3 : ℝ) * Real.log 7 : ℝ) * I) - ((((22547 / 25000 : ℝ) : ℂ) + ((43069 / 100000 : ℝ) : ℂ) * I))‖ ≤ (1547 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((3 : ℝ) * Real.log 7 : ℝ) * I) =
      Complex.exp (-((14 / 5 : ℝ) * Real.log 7 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 7 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 125000 : ℝ)) cis5_7_9 cis5_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((13421 / 20000 : ℝ) : ℂ) + ((7407 / 10000 : ℝ) : ℂ) * I)) * ((((92519 / 100000 : ℝ) : ℂ) + ((-37941 / 100000 : ℝ) : ℂ) * I)) - ((((22547 / 25000 : ℝ) : ℂ) + ((43069 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_7_11 :
    ‖Complex.exp (-((16 / 5 : ℝ) * Real.log 7 : ℝ) * I) - ((((49891 / 50000 : ℝ) : ℂ) + ((5629 / 100000 : ℝ) : ℂ) * I))‖ ≤ (841 / 250000 : ℝ) := by
  have hexp : Complex.exp (-((16 / 5 : ℝ) * Real.log 7 : ℝ) * I) =
      Complex.exp (-((3 : ℝ) * Real.log 7 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 7 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis5_7_10 cis5_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((22547 / 25000 : ℝ) : ℂ) + ((43069 / 100000 : ℝ) : ℂ) * I)) * ((((92519 / 100000 : ℝ) : ℂ) + ((-37941 / 100000 : ℝ) : ℂ) * I)) - ((((49891 / 50000 : ℝ) : ℂ) + ((5629 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_7_12 :
    ‖Complex.exp (-((17 / 5 : ℝ) * Real.log 7 : ℝ) * I) - ((((94453 / 100000 : ℝ) : ℂ) + ((-653 / 2000 : ℝ) : ℂ) * I))‖ ≤ (727 / 200000 : ℝ) := by
  have hexp : Complex.exp (-((17 / 5 : ℝ) * Real.log 7 : ℝ) * I) =
      Complex.exp (-((16 / 5 : ℝ) * Real.log 7 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 7 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cis5_7_11 cis5_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((49891 / 50000 : ℝ) : ℂ) + ((5629 / 100000 : ℝ) : ℂ) * I)) * ((((92519 / 100000 : ℝ) : ℂ) + ((-37941 / 100000 : ℝ) : ℂ) * I)) - ((((94453 / 100000 : ℝ) : ℂ) + ((-653 / 2000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_8_0 :
    ‖Complex.exp (-((1 : ℝ) * Real.log 8 : ℝ) * I) - ((((-48691 / 100000 : ℝ) : ℂ) + ((-43661 / 50000 : ℝ) : ℂ) * I))‖ ≤ (267 / 500000 : ℝ) := by
  have hlog := log8_bounds
  have hd : |((1 : ℝ) * Real.log 8) / 16 - (12997 / 100000 : ℝ)| ≤ (1 / 200000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (12997 / 100000 : ℝ)) (c0 := (19831 / 20000 : ℝ)) (s0 := (-81 / 625 : ℝ))
    (c1 := (48319 / 50000 : ℝ)) (s1 := (-25701 / 100000 : ℝ)) (c2 := (2712 / 3125 : ℝ)) (s2 := (-24837 / 50000 : ℝ))
    (c3 := (633 / 1250 : ℝ)) (s3 := (-43109 / 50000 : ℝ)) (c4 := (-48691 / 100000 : ℝ)) (s4 := (-43661 / 50000 : ℝ))
    (ε0 := (283 / 10000000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis5_8_step :
    ‖Complex.exp (-((1 / 5 : ℝ) * Real.log 8 : ℝ) * I) - ((((91469 / 100000 : ℝ) : ℂ) + ((-40397 / 100000 : ℝ) : ℂ) * I))‖ ≤ (109 / 500000 : ℝ) := by
  have hlog := log8_bounds
  have hd : |((1 / 5 : ℝ) * Real.log 8) / 16 - (2599 / 100000 : ℝ)| ≤ (31 / 10000000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (2599 / 100000 : ℝ)) (c0 := (49983 / 50000 : ℝ)) (s0 := (-2599 / 100000 : ℝ))
    (c1 := (12483 / 12500 : ℝ)) (s1 := (-1299 / 25000 : ℝ)) (c2 := (49729 / 50000 : ℝ)) (s2 := (-5189 / 50000 : ℝ))
    (c3 := (48921 / 50000 : ℝ)) (s3 := (-5161 / 25000 : ℝ)) (c4 := (91469 / 100000 : ℝ)) (s4 := (-40397 / 100000 : ℝ))
    (ε0 := (21 / 2500000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis5_8_1 :
    ‖Complex.exp (-((6 / 5 : ℝ) * Real.log 8 : ℝ) * I) - ((((-79813 / 100000 : ℝ) : ℂ) + ((-60203 / 100000 : ℝ) : ℂ) * I))‖ ≤ (379 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((6 / 5 : ℝ) * Real.log 8 : ℝ) * I) =
      Complex.exp (-((1 : ℝ) * Real.log 8 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 8 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis5_8_0 cis5_8_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-48691 / 100000 : ℝ) : ℂ) + ((-43661 / 50000 : ℝ) : ℂ) * I)) * ((((91469 / 100000 : ℝ) : ℂ) + ((-40397 / 100000 : ℝ) : ℂ) * I)) - ((((-79813 / 100000 : ℝ) : ℂ) + ((-60203 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_8_2 :
    ‖Complex.exp (-((7 / 5 : ℝ) * Real.log 8 : ℝ) * I) - ((((-24331 / 25000 : ℝ) : ℂ) + ((-913 / 4000 : ℝ) : ℂ) * I))‖ ≤ (49 / 50000 : ℝ) := by
  have hexp : Complex.exp (-((7 / 5 : ℝ) * Real.log 8 : ℝ) * I) =
      Complex.exp (-((6 / 5 : ℝ) * Real.log 8 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 8 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis5_8_1 cis5_8_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-79813 / 100000 : ℝ) : ℂ) + ((-60203 / 100000 : ℝ) : ℂ) * I)) * ((((91469 / 100000 : ℝ) : ℂ) + ((-40397 / 100000 : ℝ) : ℂ) * I)) - ((((-24331 / 25000 : ℝ) : ℂ) + ((-913 / 4000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_8_3 :
    ‖Complex.exp (-((8 / 5 : ℝ) * Real.log 8 : ℝ) * I) - ((((-49121 / 50000 : ℝ) : ℂ) + ((9219 / 50000 : ℝ) : ℂ) * I))‖ ≤ (1201 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((8 / 5 : ℝ) * Real.log 8 : ℝ) * I) =
      Complex.exp (-((7 / 5 : ℝ) * Real.log 8 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 8 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 1000000 : ℝ)) cis5_8_2 cis5_8_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-24331 / 25000 : ℝ) : ℂ) + ((-913 / 4000 : ℝ) : ℂ) * I)) * ((((91469 / 100000 : ℝ) : ℂ) + ((-40397 / 100000 : ℝ) : ℂ) * I)) - ((((-49121 / 50000 : ℝ) : ℂ) + ((9219 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_8_4 :
    ‖Complex.exp (-((9 / 5 : ℝ) * Real.log 8 : ℝ) * I) - ((((-82413 / 100000 : ℝ) : ℂ) + ((7069 / 12500 : ℝ) : ℂ) * I))‖ ≤ (57 / 40000 : ℝ) := by
  have hexp : Complex.exp (-((9 / 5 : ℝ) * Real.log 8 : ℝ) * I) =
      Complex.exp (-((8 / 5 : ℝ) * Real.log 8 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 8 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis5_8_3 cis5_8_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-49121 / 50000 : ℝ) : ℂ) + ((9219 / 50000 : ℝ) : ℂ) * I)) * ((((91469 / 100000 : ℝ) : ℂ) + ((-40397 / 100000 : ℝ) : ℂ) * I)) - ((((-82413 / 100000 : ℝ) : ℂ) + ((7069 / 12500 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_8_5 :
    ‖Complex.exp (-((2 : ℝ) * Real.log 8 : ℝ) * I) - ((((-52537 / 100000 : ℝ) : ℂ) + ((4251 / 5000 : ℝ) : ℂ) * I))‖ ≤ (329 / 200000 : ℝ) := by
  have hexp : Complex.exp (-((2 : ℝ) * Real.log 8 : ℝ) * I) =
      Complex.exp (-((9 / 5 : ℝ) * Real.log 8 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 8 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 500000 : ℝ)) cis5_8_4 cis5_8_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-82413 / 100000 : ℝ) : ℂ) + ((7069 / 12500 : ℝ) : ℂ) * I)) * ((((91469 / 100000 : ℝ) : ℂ) + ((-40397 / 100000 : ℝ) : ℂ) * I)) - ((((-52537 / 100000 : ℝ) : ℂ) + ((4251 / 5000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_8_6 :
    ‖Complex.exp (-((11 / 5 : ℝ) * Real.log 8 : ℝ) * I) - ((((-1371 / 10000 : ℝ) : ℂ) + ((9899 / 10000 : ℝ) : ℂ) * I))‖ ≤ (1871 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((11 / 5 : ℝ) * Real.log 8 : ℝ) * I) =
      Complex.exp (-((2 : ℝ) * Real.log 8 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 8 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 125000 : ℝ)) cis5_8_5 cis5_8_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-52537 / 100000 : ℝ) : ℂ) + ((4251 / 5000 : ℝ) : ℂ) * I)) * ((((91469 / 100000 : ℝ) : ℂ) + ((-40397 / 100000 : ℝ) : ℂ) * I)) - ((((-1371 / 10000 : ℝ) : ℂ) + ((9899 / 10000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_8_7 :
    ‖Complex.exp (-((12 / 5 : ℝ) * Real.log 8 : ℝ) * I) - ((((27449 / 100000 : ℝ) : ℂ) + ((24021 / 25000 : ℝ) : ℂ) * I))‖ ≤ (1049 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((12 / 5 : ℝ) * Real.log 8 : ℝ) * I) =
      Complex.exp (-((11 / 5 : ℝ) * Real.log 8 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 8 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (9 / 1000000 : ℝ)) cis5_8_6 cis5_8_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-1371 / 10000 : ℝ) : ℂ) + ((9899 / 10000 : ℝ) : ℂ) * I)) * ((((91469 / 100000 : ℝ) : ℂ) + ((-40397 / 100000 : ℝ) : ℂ) * I)) - ((((27449 / 100000 : ℝ) : ℂ) + ((24021 / 25000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_8_8 :
    ‖Complex.exp (-((13 / 5 : ℝ) * Real.log 8 : ℝ) * I) - ((((31961 / 50000 : ℝ) : ℂ) + ((76799 / 100000 : ℝ) : ℂ) * I))‖ ≤ (93 / 40000 : ℝ) := by
  have hexp : Complex.exp (-((13 / 5 : ℝ) * Real.log 8 : ℝ) * I) =
      Complex.exp (-((12 / 5 : ℝ) * Real.log 8 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 8 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (9 / 1000000 : ℝ)) cis5_8_7 cis5_8_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((27449 / 100000 : ℝ) : ℂ) + ((24021 / 25000 : ℝ) : ℂ) * I)) * ((((91469 / 100000 : ℝ) : ℂ) + ((-40397 / 100000 : ℝ) : ℂ) * I)) - ((((31961 / 50000 : ℝ) : ℂ) + ((76799 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_8_9 :
    ‖Complex.exp (-((14 / 5 : ℝ) * Real.log 8 : ℝ) * I) - ((((89493 / 100000 : ℝ) : ℂ) + ((1777 / 4000 : ℝ) : ℂ) * I))‖ ≤ (2549 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((14 / 5 : ℝ) * Real.log 8 : ℝ) * I) =
      Complex.exp (-((13 / 5 : ℝ) * Real.log 8 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 8 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis5_8_8 cis5_8_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((31961 / 50000 : ℝ) : ℂ) + ((76799 / 100000 : ℝ) : ℂ) * I)) * ((((91469 / 100000 : ℝ) : ℂ) + ((-40397 / 100000 : ℝ) : ℂ) * I)) - ((((89493 / 100000 : ℝ) : ℂ) + ((1777 / 4000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_8_10 :
    ‖Complex.exp (-((3 : ℝ) * Real.log 8 : ℝ) * I) - ((((19961 / 20000 : ℝ) : ℂ) + ((4483 / 100000 : ℝ) : ℂ) * I))‖ ≤ (1387 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((3 : ℝ) * Real.log 8 : ℝ) * I) =
      Complex.exp (-((14 / 5 : ℝ) * Real.log 8 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 8 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis5_8_9 cis5_8_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((89493 / 100000 : ℝ) : ℂ) + ((1777 / 4000 : ℝ) : ℂ) * I)) * ((((91469 / 100000 : ℝ) : ℂ) + ((-40397 / 100000 : ℝ) : ℂ) * I)) - ((((19961 / 20000 : ℝ) : ℂ) + ((4483 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_8_11 :
    ‖Complex.exp (-((16 / 5 : ℝ) * Real.log 8 : ℝ) * I) - ((((46551 / 50000 : ℝ) : ℂ) + ((-18109 / 50000 : ℝ) : ℂ) * I))‖ ≤ (2999 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((16 / 5 : ℝ) * Real.log 8 : ℝ) * I) =
      Complex.exp (-((3 : ℝ) * Real.log 8 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 8 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis5_8_10 cis5_8_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((19961 / 20000 : ℝ) : ℂ) + ((4483 / 100000 : ℝ) : ℂ) * I)) * ((((91469 / 100000 : ℝ) : ℂ) + ((-40397 / 100000 : ℝ) : ℂ) * I)) - ((((46551 / 50000 : ℝ) : ℂ) + ((-18109 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_8_12 :
    ‖Complex.exp (-((17 / 5 : ℝ) * Real.log 8 : ℝ) * I) - ((((2204 / 3125 : ℝ) : ℂ) + ((-70739 / 100000 : ℝ) : ℂ) * I))‖ ≤ (1613 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((17 / 5 : ℝ) * Real.log 8 : ℝ) * I) =
      Complex.exp (-((16 / 5 : ℝ) * Real.log 8 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 8 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (9 / 1000000 : ℝ)) cis5_8_11 cis5_8_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((46551 / 50000 : ℝ) : ℂ) + ((-18109 / 50000 : ℝ) : ℂ) * I)) * ((((91469 / 100000 : ℝ) : ℂ) + ((-40397 / 100000 : ℝ) : ℂ) * I)) - ((((2204 / 3125 : ℝ) : ℂ) + ((-70739 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_9_0 :
    ‖Complex.exp (-((1 : ℝ) * Real.log 9 : ℝ) * I) - ((((-29311 / 50000 : ℝ) : ℂ) + ((-8099 / 10000 : ℝ) : ℂ) * I))‖ ≤ (233 / 500000 : ℝ) := by
  have hlog := log9_bounds
  have hd : |((1 : ℝ) * Real.log 9) / 16 - (13733 / 100000 : ℝ)| ≤ (37 / 10000000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (13733 / 100000 : ℝ)) (c0 := (99057 / 100000 : ℝ)) (s0 := (-1369 / 10000 : ℝ))
    (c1 := (96249 / 100000 : ℝ)) (s1 := (-13561 / 50000 : ℝ)) (c2 := (85283 / 100000 : ℝ)) (s2 := (-52209 / 100000 : ℝ))
    (c3 := (22737 / 50000 : ℝ)) (s3 := (-89051 / 100000 : ℝ)) (c4 := (-29311 / 50000 : ℝ)) (s4 := (-8099 / 10000 : ℝ))
    (ε0 := (247 / 10000000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis5_9_step :
    ‖Complex.exp (-((1 / 5 : ℝ) * Real.log 9 : ℝ) * I) - ((((90491 / 100000 : ℝ) : ℂ) + ((-21277 / 50000 : ℝ) : ℂ) * I))‖ ≤ (7 / 25000 : ℝ) := by
  have hlog := log9_bounds
  have hd : |((1 / 5 : ℝ) * Real.log 9) / 16 - (2747 / 100000 : ℝ)| ≤ (3 / 625000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (2747 / 100000 : ℝ)) (c0 := (49981 / 50000 : ℝ)) (s0 := (-2747 / 100000 : ℝ))
    (c1 := (99849 / 100000 : ℝ)) (s1 := (-1373 / 25000 : ℝ)) (c2 := (24849 / 25000 : ℝ)) (s2 := (-10967 / 100000 : ℝ))
    (c3 := (97593 / 100000 : ℝ)) (s3 := (-10901 / 50000 : ℝ)) (c4 := (90491 / 100000 : ℝ)) (s4 := (-21277 / 50000 : ℝ))
    (ε0 := (11 / 1000000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis5_9_1 :
    ‖Complex.exp (-((6 / 5 : ℝ) * Real.log 9 : ℝ) * I) - ((((-10939 / 12500 : ℝ) : ℂ) + ((-48343 / 100000 : ℝ) : ℂ) * I))‖ ≤ (751 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((6 / 5 : ℝ) * Real.log 9 : ℝ) * I) =
      Complex.exp (-((1 : ℝ) * Real.log 9 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 9 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cis5_9_0 cis5_9_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-29311 / 50000 : ℝ) : ℂ) + ((-8099 / 10000 : ℝ) : ℂ) * I)) * ((((90491 / 100000 : ℝ) : ℂ) + ((-21277 / 50000 : ℝ) : ℂ) * I)) - ((((-10939 / 12500 : ℝ) : ℂ) + ((-48343 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_9_2 :
    ‖Complex.exp (-((7 / 5 : ℝ) * Real.log 9 : ℝ) * I) - ((((-49881 / 50000 : ℝ) : ℂ) + ((-3253 / 50000 : ℝ) : ℂ) * I))‖ ≤ (1037 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((7 / 5 : ℝ) * Real.log 9 : ℝ) * I) =
      Complex.exp (-((6 / 5 : ℝ) * Real.log 9 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 9 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis5_9_1 cis5_9_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-10939 / 12500 : ℝ) : ℂ) + ((-48343 / 100000 : ℝ) : ℂ) * I)) * ((((90491 / 100000 : ℝ) : ℂ) + ((-21277 / 50000 : ℝ) : ℂ) * I)) - ((((-49881 / 50000 : ℝ) : ℂ) + ((-3253 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_9_3 :
    ‖Complex.exp (-((8 / 5 : ℝ) * Real.log 9 : ℝ) * I) - ((((-23261 / 25000 : ℝ) : ℂ) + ((7313 / 20000 : ℝ) : ℂ) * I))‖ ≤ (1323 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((8 / 5 : ℝ) * Real.log 9 : ℝ) * I) =
      Complex.exp (-((7 / 5 : ℝ) * Real.log 9 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 9 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cis5_9_2 cis5_9_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-49881 / 50000 : ℝ) : ℂ) + ((-3253 / 50000 : ℝ) : ℂ) * I)) * ((((90491 / 100000 : ℝ) : ℂ) + ((-21277 / 50000 : ℝ) : ℂ) * I)) - ((((-23261 / 25000 : ℝ) : ℂ) + ((7313 / 20000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_9_4 :
    ‖Complex.exp (-((9 / 5 : ℝ) * Real.log 9 : ℝ) * I) - ((((-68637 / 100000 : ℝ) : ℂ) + ((36341 / 50000 : ℝ) : ℂ) * I))‖ ≤ (201 / 125000 : ℝ) := by
  have hexp : Complex.exp (-((9 / 5 : ℝ) * Real.log 9 : ℝ) * I) =
      Complex.exp (-((8 / 5 : ℝ) * Real.log 9 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 9 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cis5_9_3 cis5_9_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-23261 / 25000 : ℝ) : ℂ) + ((7313 / 20000 : ℝ) : ℂ) * I)) * ((((90491 / 100000 : ℝ) : ℂ) + ((-21277 / 50000 : ℝ) : ℂ) * I)) - ((((-68637 / 100000 : ℝ) : ℂ) + ((36341 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_9_5 :
    ‖Complex.exp (-((2 : ℝ) * Real.log 9 : ℝ) * I) - ((((-31181 / 100000 : ℝ) : ℂ) + ((47489 / 50000 : ℝ) : ℂ) * I))‖ ≤ (379 / 200000 : ℝ) := by
  have hexp : Complex.exp (-((2 : ℝ) * Real.log 9 : ℝ) * I) =
      Complex.exp (-((9 / 5 : ℝ) * Real.log 9 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 9 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis5_9_4 cis5_9_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-68637 / 100000 : ℝ) : ℂ) + ((36341 / 50000 : ℝ) : ℂ) * I)) * ((((90491 / 100000 : ℝ) : ℂ) + ((-21277 / 50000 : ℝ) : ℂ) * I)) - ((((-31181 / 100000 : ℝ) : ℂ) + ((47489 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_9_6 :
    ‖Complex.exp (-((11 / 5 : ℝ) * Real.log 9 : ℝ) * I) - ((((12201 / 100000 : ℝ) : ℂ) + ((19843 / 20000 : ℝ) : ℂ) * I))‖ ≤ (2179 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((11 / 5 : ℝ) * Real.log 9 : ℝ) * I) =
      Complex.exp (-((2 : ℝ) * Real.log 9 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 9 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cis5_9_5 cis5_9_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-31181 / 100000 : ℝ) : ℂ) + ((47489 / 50000 : ℝ) : ℂ) * I)) * ((((90491 / 100000 : ℝ) : ℂ) + ((-21277 / 50000 : ℝ) : ℂ) * I)) - ((((12201 / 100000 : ℝ) : ℂ) + ((19843 / 20000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_9_7 :
    ‖Complex.exp (-((12 / 5 : ℝ) * Real.log 9 : ℝ) * I) - ((((53261 / 100000 : ℝ) : ℂ) + ((84589 / 100000 : ℝ) : ℂ) * I))‖ ≤ (1233 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((12 / 5 : ℝ) * Real.log 9 : ℝ) * I) =
      Complex.exp (-((11 / 5 : ℝ) * Real.log 9 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 9 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis5_9_6 cis5_9_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((12201 / 100000 : ℝ) : ℂ) + ((19843 / 20000 : ℝ) : ℂ) * I)) * ((((90491 / 100000 : ℝ) : ℂ) + ((-21277 / 50000 : ℝ) : ℂ) * I)) - ((((53261 / 100000 : ℝ) : ℂ) + ((84589 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_9_8 :
    ‖Complex.exp (-((13 / 5 : ℝ) * Real.log 9 : ℝ) * I) - ((((2631 / 3125 : ℝ) : ℂ) + ((53881 / 100000 : ℝ) : ℂ) * I))‖ ≤ (2753 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((13 / 5 : ℝ) * Real.log 9 : ℝ) * I) =
      Complex.exp (-((12 / 5 : ℝ) * Real.log 9 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 9 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis5_9_7 cis5_9_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((53261 / 100000 : ℝ) : ℂ) + ((84589 / 100000 : ℝ) : ℂ) * I)) * ((((90491 / 100000 : ℝ) : ℂ) + ((-21277 / 50000 : ℝ) : ℂ) * I)) - ((((2631 / 3125 : ℝ) : ℂ) + ((53881 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_9_9 :
    ‖Complex.exp (-((14 / 5 : ℝ) * Real.log 9 : ℝ) * I) - ((((19823 / 20000 : ℝ) : ℂ) + ((1293 / 10000 : ℝ) : ℂ) * I))‖ ≤ (19 / 6250 : ℝ) := by
  have hexp : Complex.exp (-((14 / 5 : ℝ) * Real.log 9 : ℝ) * I) =
      Complex.exp (-((13 / 5 : ℝ) * Real.log 9 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 9 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis5_9_8 cis5_9_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((2631 / 3125 : ℝ) : ℂ) + ((53881 / 100000 : ℝ) : ℂ) * I)) * ((((90491 / 100000 : ℝ) : ℂ) + ((-21277 / 50000 : ℝ) : ℂ) * I)) - ((((19823 / 20000 : ℝ) : ℂ) + ((1293 / 10000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_9_10 :
    ‖Complex.exp (-((3 : ℝ) * Real.log 9 : ℝ) * I) - ((((11899 / 12500 : ℝ) : ℂ) + ((-30477 / 100000 : ℝ) : ℂ) * I))‖ ≤ (133 / 40000 : ℝ) := by
  have hexp : Complex.exp (-((3 : ℝ) * Real.log 9 : ℝ) * I) =
      Complex.exp (-((14 / 5 : ℝ) * Real.log 9 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 9 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cis5_9_9 cis5_9_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((19823 / 20000 : ℝ) : ℂ) + ((1293 / 10000 : ℝ) : ℂ) * I)) * ((((90491 / 100000 : ℝ) : ℂ) + ((-21277 / 50000 : ℝ) : ℂ) * I)) - ((((11899 / 12500 : ℝ) : ℂ) + ((-30477 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_9_11 :
    ‖Complex.exp (-((16 / 5 : ℝ) * Real.log 9 : ℝ) * I) - ((((73171 / 100000 : ℝ) : ℂ) + ((-68087 / 100000 : ℝ) : ℂ) * I))‖ ≤ (1803 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((16 / 5 : ℝ) * Real.log 9 : ℝ) * I) =
      Complex.exp (-((3 : ℝ) * Real.log 9 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 9 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 1000000 : ℝ)) cis5_9_10 cis5_9_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((11899 / 12500 : ℝ) : ℂ) + ((-30477 / 100000 : ℝ) : ℂ) * I)) * ((((90491 / 100000 : ℝ) : ℂ) + ((-21277 / 50000 : ℝ) : ℂ) * I)) - ((((73171 / 100000 : ℝ) : ℂ) + ((-68087 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cis5_9_12 :
    ‖Complex.exp (-((17 / 5 : ℝ) * Real.log 9 : ℝ) * I) - ((((37239 / 100000 : ℝ) : ℂ) + ((-371 / 400 : ℝ) : ℂ) * I))‖ ≤ (3893 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((17 / 5 : ℝ) * Real.log 9 : ℝ) * I) =
      Complex.exp (-((16 / 5 : ℝ) * Real.log 9 : ℝ) * I) *
        Complex.exp (-((1 / 5 : ℝ) * Real.log 9 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cis5_9_11 cis5_9_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((73171 / 100000 : ℝ) : ℂ) + ((-68087 / 100000 : ℝ) : ℂ) * I)) * ((((90491 / 100000 : ℝ) : ℂ) + ((-21277 / 50000 : ℝ) : ℂ) * I)) - ((((37239 / 100000 : ℝ) : ℂ) + ((-371 / 400 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma a5_6_0 :
    em4Aq 5 6 (1 / 2 + ((1 : ℝ) : ℂ) * I) = ((117847 / 2073600 : ℝ) : ℂ) + ((-2781859 / 3110400 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_6_0 : ‖em4Aq 5 6 (1 / 2 + ((1 : ℝ) : ℂ) * I)‖ ≤ (4481 / 5000 : ℝ) := by
  rw [a5_6_0]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_7_0 :
    em4Aq 5 7 (1 / 2 + ((1 : ℝ) : ℂ) * I) = ((-4533 / 156800 : ℝ) : ℂ) + ((-5249779 / 4939200 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_7_0 : ‖em4Aq 5 7 (1 / 2 + ((1 : ℝ) : ℂ) * I)‖ ≤ (10633 / 10000 : ℝ) := by
  rw [a5_7_0]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_8_0 :
    em4Aq 5 8 (1 / 2 + ((1 : ℝ) : ℂ) * I) = ((-185251 / 1638400 : ℝ) : ℂ) + ((-9065059 / 7372800 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_8_0 : ‖em4Aq 5 8 (1 / 2 + ((1 : ℝ) : ℂ) * I)‖ ≤ (3087 / 2500 : ℝ) := by
  rw [a5_8_0]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_9_0 :
    em4Aq 5 9 (1 / 2 + ((1 : ℝ) : ℂ) * I) = ((-1373273 / 6998400 : ℝ) : ℂ) + ((-14642419 / 10497600 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_9_0 : ‖em4Aq 5 9 (1 / 2 + ((1 : ℝ) : ℂ) * I)‖ ≤ (7043 / 5000 : ℝ) := by
  rw [a5_9_0]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma hp4_5_0 :
    ‖(1 / 2 + ((1 : ℝ) : ℂ) * I) * (1 / 2 + ((1 : ℝ) : ℂ) * I + 1) *
      (1 / 2 + ((1 : ℝ) : ℂ) * I + 2) * (1 / 2 + ((1 : ℝ) : ℂ) * I + 3)‖ ≤ (3951 / 200 : ℝ) :=
  norm_P4_half_it_le (by norm_num) (by norm_num)

private lemma a5_6_1 :
    em4Aq 5 6 (1 / 2 + ((6 / 5 : ℝ) : ℂ) * I) = ((2570731 / 14017536 : ℝ) : ℂ) + ((-13542599 / 17521920 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_6_1 : ‖em4Aq 5 6 (1 / 2 + ((6 / 5 : ℝ) : ℂ) * I)‖ ≤ (993 / 1250 : ℝ) := by
  rw [a5_6_1]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_7_1 :
    em4Aq 5 7 (1 / 2 + ((6 / 5 : ℝ) : ℂ) * I) = ((874729 / 7419776 : ℝ) : ℂ) + ((-25744919 / 27824160 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_7_1 : ‖em4Aq 5 7 (1 / 2 + ((6 / 5 : ℝ) : ℂ) * I)‖ ≤ (583 / 625 : ℝ) := by
  rw [a5_7_1]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_8_1 :
    em4Aq 5 8 (1 / 2 + ((6 / 5 : ℝ) : ℂ) * I) = ((600633 / 11075584 : ℝ) : ℂ) + ((-44662919 / 41533440 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_8_1 : ‖em4Aq 5 8 (1 / 2 + ((6 / 5 : ℝ) : ℂ) * I)‖ ≤ (673 / 625 : ℝ) := by
  rw [a5_8_1]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_9_1 :
    em4Aq 5 9 (1 / 2 + ((6 / 5 : ℝ) : ℂ) * I) = ((-392645 / 47309184 : ℝ) : ℂ) + ((-72370199 / 59136480 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_9_1 : ‖em4Aq 5 9 (1 / 2 + ((6 / 5 : ℝ) : ℂ) * I)‖ ≤ (12239 / 10000 : ℝ) := by
  rw [a5_9_1]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma hp4_5_1 :
    ‖(1 / 2 + ((6 / 5 : ℝ) : ℂ) * I) * (1 / 2 + ((6 / 5 : ℝ) : ℂ) * I + 1) *
      (1 / 2 + ((6 / 5 : ℝ) : ℂ) * I + 2) * (1 / 2 + ((6 / 5 : ℝ) : ℂ) * I + 3)‖ ≤ (25623 / 1000 : ℝ) :=
  norm_P4_half_it_le (by norm_num) (by norm_num)

private lemma a5_6_2 :
    em4Aq 5 6 (1 / 2 + ((7 / 5 : ℝ) : ℂ) * I) = ((4927475 / 18330624 : ℝ) : ℂ) + ((-91729673 / 137479680 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_6_2 : ‖em4Aq 5 6 (1 / 2 + ((7 / 5 : ℝ) : ℂ) * I)‖ ≤ (3597 / 5000 : ℝ) := by
  rw [a5_6_2]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_7_2 :
    em4Aq 5 7 (1 / 2 + ((7 / 5 : ℝ) : ℂ) * I) = ((2100993 / 9702784 : ℝ) : ℂ) + ((-25144319 / 31187520 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_7_2 : ‖em4Aq 5 7 (1 / 2 + ((7 / 5 : ℝ) : ℂ) * I)‖ ≤ (8349 / 10000 : ℝ) := by
  rw [a5_7_2]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_8_2 :
    em4Aq 5 8 (1 / 2 + ((7 / 5 : ℝ) : ℂ) * I) = ((2410129 / 14483456 : ℝ) : ℂ) + ((-307125833 / 325877760 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_8_2 : ‖em4Aq 5 8 (1 / 2 + ((7 / 5 : ℝ) : ℂ) * I)‖ ≤ (9571 / 10000 : ℝ) := by
  rw [a5_8_2]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_9_2 :
    em4Aq 5 9 (1 / 2 + ((7 / 5 : ℝ) : ℂ) * I) = ((7273091 / 61865856 : ℝ) : ℂ) + ((-499591673 / 463993920 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_9_2 : ‖em4Aq 5 9 (1 / 2 + ((7 / 5 : ℝ) : ℂ) * I)‖ ≤ (677 / 625 : ℝ) := by
  rw [a5_9_2]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma hp4_5_2 :
    ‖(1 / 2 + ((7 / 5 : ℝ) : ℂ) * I) * (1 / 2 + ((7 / 5 : ℝ) : ℂ) * I + 1) *
      (1 / 2 + ((7 / 5 : ℝ) : ℂ) * I + 2) * (1 / 2 + ((7 / 5 : ℝ) : ℂ) * I + 3)‖ ≤ (32947 / 1000 : ℝ) :=
  norm_P4_half_it_le (by norm_num) (by norm_num)

private lemma a5_6_3 :
    em4Aq 5 6 (1 / 2 + ((8 / 5 : ℝ) : ℂ) * I) = ((7666955 / 23307264 : ℝ) : ℂ) + ((-12591719 / 21850560 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_6_3 : ‖em4Aq 5 6 (1 / 2 + ((8 / 5 : ℝ) : ℂ) * I)‖ ≤ (1659 / 2500 : ℝ) := by
  rw [a5_6_3]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_7_3 :
    em4Aq 5 7 (1 / 2 + ((8 / 5 : ℝ) : ℂ) * I) = ((3522633 / 12337024 : ℝ) : ℂ) + ((-24444599 / 34697880 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_7_3 : ‖em4Aq 5 7 (1 / 2 + ((8 / 5 : ℝ) : ℂ) * I)‖ ≤ (3801 / 5000 : ℝ) := by
  rw [a5_7_3]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_8_3 :
    em4Aq 5 8 (1 / 2 + ((8 / 5 : ℝ) : ℂ) * I) = ((4504729 / 18415616 : ℝ) : ℂ) + ((-42959399 / 51793920 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_8_3 : ‖em4Aq 5 8 (1 / 2 + ((8 / 5 : ℝ) : ℂ) * I)‖ ≤ (1081 / 1250 : ℝ) := by
  rw [a5_8_3]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_9_3 :
    em4Aq 5 9 (1 / 2 + ((8 / 5 : ℝ) : ℂ) * I) = ((16138331 / 78662016 : ℝ) : ℂ) + ((-70209719 / 73745640 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_9_3 : ‖em4Aq 5 9 (1 / 2 + ((8 / 5 : ℝ) : ℂ) * I)‖ ≤ (487 / 500 : ℝ) := by
  rw [a5_9_3]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma hp4_5_3 :
    ‖(1 / 2 + ((8 / 5 : ℝ) : ℂ) * I) * (1 / 2 + ((8 / 5 : ℝ) : ℂ) * I + 1) *
      (1 / 2 + ((8 / 5 : ℝ) : ℂ) * I + 2) * (1 / 2 + ((8 / 5 : ℝ) : ℂ) * I + 3)‖ ≤ (8399 / 200 : ℝ) :=
  norm_P4_half_it_le (by norm_num) (by norm_num)

private lemma a5_6_4 :
    em4Aq 5 6 (1 / 2 + ((9 / 5 : ℝ) : ℂ) * I) = ((10797811 / 28947456 : ℝ) : ℂ) + ((-12002159 / 24122880 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_6_4 : ‖em4Aq 5 6 (1 / 2 + ((9 / 5 : ℝ) : ℂ) * I)‖ ≤ (6219 / 10000 : ℝ) := by
  rw [a5_6_4]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_7_4 :
    em4Aq 5 7 (1 / 2 + ((9 / 5 : ℝ) : ℂ) * I) = ((734647 / 2188928 : ℝ) : ℂ) + ((-23642879 / 38306240 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_7_4 : ‖em4Aq 5 7 (1 / 2 + ((9 / 5 : ℝ) : ℂ) * I)‖ ≤ (3513 / 5000 : ℝ) := by
  rw [a5_7_4]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_8_4 :
    em4Aq 5 8 (1 / 2 + ((9 / 5 : ℝ) : ℂ) * I) = ((6887313 / 22872064 : ℝ) : ℂ) + ((-41912879 / 57180160 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_8_4 : ‖em4Aq 5 8 (1 / 2 + ((9 / 5 : ℝ) : ℂ) * I)‖ ≤ (317 / 400 : ℝ) := by
  rw [a5_8_4]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_9_4 :
    em4Aq 5 9 (1 / 2 + ((9 / 5 : ℝ) : ℂ) * I) = ((26211715 / 97697664 : ℝ) : ℂ) + ((-68885759 / 81414720 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_9_4 : ‖em4Aq 5 9 (1 / 2 + ((9 / 5 : ℝ) : ℂ) * I)‖ ≤ (8877 / 10000 : ℝ) := by
  rw [a5_9_4]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma hp4_5_4 :
    ‖(1 / 2 + ((9 / 5 : ℝ) : ℂ) * I) * (1 / 2 + ((9 / 5 : ℝ) : ℂ) * I + 1) *
      (1 / 2 + ((9 / 5 : ℝ) : ℂ) * I + 2) * (1 / 2 + ((9 / 5 : ℝ) : ℂ) * I + 3)‖ ≤ (6634 / 125 : ℝ) :=
  norm_P4_half_it_le (by norm_num) (by norm_num)

private lemma a5_6_5 :
    em4Aq 5 6 (1 / 2 + ((2 : ℝ) : ℂ) * I) = ((2865967 / 7050240 : ℝ) : ℂ) + ((-2266459 / 5287680 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_6_5 : ‖em4Aq 5 6 (1 / 2 + ((2 : ℝ) : ℂ) * I)‖ ≤ (1477 / 2500 : ℝ) := by
  rw [a5_6_5]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_7_5 :
    em4Aq 5 7 (1 / 2 + ((2 : ℝ) : ℂ) * I) = ((1392789 / 3731840 : ℝ) : ℂ) + ((-649597 / 1199520 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_7_5 : ‖em4Aq 5 7 (1 / 2 + ((2 : ℝ) : ℂ) * I)‖ ≤ (6577 / 10000 : ℝ) := by
  rw [a5_7_5]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_8_5 :
    em4Aq 5 8 (1 / 2 + ((2 : ℝ) : ℂ) * I) = ((1912229 / 5570560 : ℝ) : ℂ) + ((-8146459 / 12533760 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_8_5 : ‖em4Aq 5 8 (1 / 2 + ((2 : ℝ) : ℂ) * I)‖ ≤ (7351 / 10000 : ℝ) := by
  rw [a5_8_5]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_9_5 :
    em4Aq 5 9 (1 / 2 + ((2 : ℝ) : ℂ) * I) = ((7500607 / 23794560 : ℝ) : ℂ) + ((-13479019 / 17845920 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_9_5 : ‖em4Aq 5 9 (1 / 2 + ((2 : ℝ) : ℂ) * I)‖ ≤ (1637 / 2000 : ℝ) := by
  rw [a5_9_5]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma hp4_5_5 :
    ‖(1 / 2 + ((2 : ℝ) : ℂ) * I) * (1 / 2 + ((2 : ℝ) : ℂ) * I + 1) *
      (1 / 2 + ((2 : ℝ) : ℂ) * I + 2) * (1 / 2 + ((2 : ℝ) : ℂ) * I + 3)‖ ≤ (16629 / 250 : ℝ) :=
  norm_P4_half_it_le (by norm_num) (by norm_num)

private lemma a5_6_6 :
    em4Aq 5 6 (1 / 2 + ((11 / 5 : ℝ) : ℂ) * I) = ((18273971 / 42218496 : ℝ) : ℂ) + ((-116363269 / 316638720 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_6_6 : ‖em4Aq 5 6 (1 / 2 + ((11 / 5 : ℝ) : ℂ) * I)‖ ≤ (5679 / 10000 : ℝ) := by
  rw [a5_6_6]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_7_6 :
    em4Aq 5 7 (1 / 2 + ((11 / 5 : ℝ) : ℂ) * I) = ((8990529 / 22347136 : ℝ) : ℂ) + ((-34131427 / 71830080 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_7_6 : ‖em4Aq 5 7 (1 / 2 + ((11 / 5 : ℝ) : ℂ) * I)‖ ≤ (6227 / 10000 : ℝ) := by
  rw [a5_7_6]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_8_6 :
    em4Aq 5 8 (1 / 2 + ((11 / 5 : ℝ) : ℂ) * I) = ((12529873 / 33357824 : ℝ) : ℂ) + ((-433553989 / 750551040 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_8_6 : ‖em4Aq 5 8 (1 / 2 + ((11 / 5 : ℝ) : ℂ) * I)‖ ≤ (6891 / 10000 : ℝ) := by
  rw [a5_8_6]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_9_6 :
    em4Aq 5 9 (1 / 2 + ((11 / 5 : ℝ) : ℂ) * I) = ((50023235 / 142487424 : ℝ) : ℂ) + ((-723074869 / 1068655680 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_9_6 : ‖em4Aq 5 9 (1 / 2 + ((11 / 5 : ℝ) : ℂ) * I)‖ ≤ (7623 / 10000 : ℝ) := by
  rw [a5_9_6]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma hp4_5_6 :
    ‖(1 / 2 + ((11 / 5 : ℝ) : ℂ) * I) * (1 / 2 + ((11 / 5 : ℝ) : ℂ) * I + 1) *
      (1 / 2 + ((11 / 5 : ℝ) : ℂ) * I + 2) * (1 / 2 + ((11 / 5 : ℝ) : ℂ) * I + 3)‖ ≤ (82703 / 1000 : ℝ) :=
  norm_P4_half_it_le (by norm_num) (by norm_num)

private lemma a5_6_7 :
    em4Aq 5 6 (1 / 2 + ((12 / 5 : ℝ) : ℂ) * I) = ((22642315 / 49849344 : ℝ) : ℂ) + ((-9736679 / 31155840 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_6_7 : ‖em4Aq 5 6 (1 / 2 + ((12 / 5 : ℝ) : ℂ) * I)‖ ≤ (2757 / 5000 : ℝ) := by
  rw [a5_6_7]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_7_7 :
    em4Aq 5 7 (1 / 2 + ((12 / 5 : ℝ) : ℂ) * I) = ((1603759 / 3769472 : ℝ) : ℂ) + ((-20591159 / 49474320 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_7_7 : ‖em4Aq 5 7 (1 / 2 + ((12 / 5 : ℝ) : ℂ) * I)‖ ≤ (372 / 625 : ℝ) := by
  rw [a5_7_7]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_8_7 :
    em4Aq 5 8 (1 / 2 + ((12 / 5 : ℝ) : ℂ) * I) = ((15797529 / 39387136 : ℝ) : ℂ) + ((-37953959 / 73850880 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_8_7 : ‖em4Aq 5 8 (1 / 2 + ((12 / 5 : ℝ) : ℂ) * I)‖ ≤ (163 / 250 : ℝ) := by
  rw [a5_8_7]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_9_7 :
    em4Aq 5 9 (1 / 2 + ((12 / 5 : ℝ) : ℂ) * I) = ((63784411 / 168241536 : ℝ) : ℂ) + ((-63898679 / 105150960 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_9_7 : ‖em4Aq 5 9 (1 / 2 + ((12 / 5 : ℝ) : ℂ) * I)‖ ≤ (7163 / 10000 : ℝ) := by
  rw [a5_9_7]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma hp4_5_7 :
    ‖(1 / 2 + ((12 / 5 : ℝ) : ℂ) * I) * (1 / 2 + ((12 / 5 : ℝ) : ℂ) * I + 1) *
      (1 / 2 + ((12 / 5 : ℝ) : ℂ) * I + 2) * (1 / 2 + ((12 / 5 : ℝ) : ℂ) * I + 3)‖ ≤ (102043 / 1000 : ℝ) :=
  norm_P4_half_it_le (by norm_num) (by norm_num)

private lemma a5_6_8 :
    em4Aq 5 6 (1 / 2 + ((13 / 5 : ℝ) : ℂ) * I) = ((27448115 / 58143744 : ℝ) : ℂ) + ((-114432227 / 436078080 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_6_8 : ‖em4Aq 5 6 (1 / 2 + ((13 / 5 : ℝ) : ℂ) * I)‖ ≤ (2701 / 5000 : ℝ) := by
  rw [a5_6_8]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_7_8 :
    em4Aq 5 7 (1 / 2 + ((13 / 5 : ℝ) : ℂ) * I) = ((13675713 / 30776704 : ℝ) : ℂ) + ((-251484467 / 692475840 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_7_8 : ‖em4Aq 5 7 (1 / 2 + ((13 / 5 : ℝ) : ℂ) * I)‖ ≤ (5739 / 10000 : ℝ) := by
  rw [a5_7_8]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_8_8 :
    em4Aq 5 8 (1 / 2 + ((13 / 5 : ℝ) : ℂ) * I) = ((19368529 / 45940736 : ℝ) : ℂ) + ((-472520867 / 1033666560 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_8_8 : ‖em4Aq 5 8 (1 / 2 + ((13 / 5 : ℝ) : ℂ) * I)‖ ≤ (6219 / 10000 : ℝ) := by
  rw [a5_8_8]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_9_8 :
    em4Aq 5 9 (1 / 2 + ((13 / 5 : ℝ) : ℂ) * I) = ((78799811 / 196235136 : ℝ) : ℂ) + ((-804498227 / 1471763520 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_9_8 : ‖em4Aq 5 9 (1 / 2 + ((13 / 5 : ℝ) : ℂ) * I)‖ ≤ (6783 / 10000 : ℝ) := by
  rw [a5_9_8]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma hp4_5_8 :
    ‖(1 / 2 + ((13 / 5 : ℝ) : ℂ) * I) * (1 / 2 + ((13 / 5 : ℝ) : ℂ) * I + 1) *
      (1 / 2 + ((13 / 5 : ℝ) : ℂ) * I + 2) * (1 / 2 + ((13 / 5 : ℝ) : ℂ) * I + 3)‖ ≤ (15623 / 125 : ℝ) :=
  norm_P4_half_it_le (by norm_num) (by norm_num)

private lemma a5_6_9 :
    em4Aq 5 6 (1 / 2 + ((14 / 5 : ℝ) : ℂ) * I) = ((32705771 / 67101696 : ℝ) : ℂ) + ((-54397553 / 251631360 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_6_9 : ‖em4Aq 5 6 (1 / 2 + ((14 / 5 : ℝ) : ℂ) * I)‖ ≤ (1333 / 2500 : ℝ) := by
  rw [a5_6_9]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_7_9 :
    em4Aq 5 7 (1 / 2 + ((14 / 5 : ℝ) : ℂ) * I) = ((16343529 / 35518336 : ℝ) : ℂ) + ((-17976599 / 57083040 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_7_9 : ‖em4Aq 5 7 (1 / 2 + ((14 / 5 : ℝ) : ℂ) * I)‖ ≤ (697 / 1250 : ℝ) := by
  rw [a5_7_9]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_8_9 :
    em4Aq 5 8 (1 / 2 + ((14 / 5 : ℝ) : ℂ) * I) = ((23247673 / 53018624 : ℝ) : ℂ) + ((-242134193 / 596459520 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_8_9 : ‖em4Aq 5 8 (1 / 2 + ((14 / 5 : ℝ) : ℂ) * I)‖ ≤ (747 / 1250 : ℝ) := by
  rw [a5_8_9]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_9_9 :
    em4Aq 5 9 (1 / 2 + ((14 / 5 : ℝ) : ℂ) * I) = ((95083835 / 226468224 : ℝ) : ℂ) + ((-417806753 / 849255840 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_9_9 : ‖em4Aq 5 9 (1 / 2 + ((14 / 5 : ℝ) : ℂ) * I)‖ ≤ (1617 / 2500 : ℝ) := by
  rw [a5_9_9]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma hp4_5_9 :
    ‖(1 / 2 + ((14 / 5 : ℝ) : ℂ) * I) * (1 / 2 + ((14 / 5 : ℝ) : ℂ) * I + 1) *
      (1 / 2 + ((14 / 5 : ℝ) : ℂ) * I + 2) * (1 / 2 + ((14 / 5 : ℝ) : ℂ) * I + 3)‖ ≤ (19001 / 125 : ℝ) :=
  norm_P4_half_it_le (by norm_num) (by norm_num)

private lemma a5_6_10 :
    em4Aq 5 6 (1 / 2 + ((3 : ℝ) : ℂ) * I) = ((7686167 / 15344640 : ℝ) : ℂ) + ((-1327459 / 7672320 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_6_10 : ‖em4Aq 5 6 (1 / 2 + ((3 : ℝ) : ℂ) * I)‖ ≤ (53 / 100 : ℝ) := by
  rw [a5_6_10]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_7_10 :
    em4Aq 5 7 (1 / 2 + ((3 : ℝ) : ℂ) * I) = ((3846989 / 8122240 : ℝ) : ℂ) + ((-3296179 / 12183360 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_7_10 : ‖em4Aq 5 7 (1 / 2 + ((3 : ℝ) : ℂ) * I)‖ ≤ (1091 / 2000 : ℝ) := by
  rw [a5_7_10]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_8_10 :
    em4Aq 5 8 (1 / 2 + ((3 : ℝ) : ℂ) * I) = ((5488029 / 12124160 : ℝ) : ℂ) + ((-6535459 / 18186240 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_8_10 : ‖em4Aq 5 8 (1 / 2 + ((3 : ℝ) : ℂ) * I)‖ ≤ (289 / 500 : ℝ) := by
  rw [a5_8_10]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_9_10 :
    em4Aq 5 9 (1 / 2 + ((3 : ℝ) : ℂ) * I) = ((22530407 / 51788160 : ℝ) : ℂ) + ((-11460019 / 25894080 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_9_10 : ‖em4Aq 5 9 (1 / 2 + ((3 : ℝ) : ℂ) * I)‖ ≤ (3103 / 5000 : ℝ) := by
  rw [a5_9_10]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma hp4_5_10 :
    ‖(1 / 2 + ((3 : ℝ) : ℂ) * I) * (1 / 2 + ((3 : ℝ) : ℂ) * I + 1) *
      (1 / 2 + ((3 : ℝ) : ℂ) * I + 2) * (1 / 2 + ((3 : ℝ) : ℂ) * I + 3)‖ ≤ (91819 / 500 : ℝ) :=
  norm_P4_half_it_le (by norm_num) (by norm_num)

private lemma a5_6_11 :
    em4Aq 5 6 (1 / 2 + ((16 / 5 : ℝ) : ℂ) * I) = ((44640011 / 87008256 : ℝ) : ℂ) + ((-5395559 / 40785120 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_6_11 : ‖em4Aq 5 6 (1 / 2 + ((16 / 5 : ℝ) : ℂ) * I)‖ ≤ (5299 / 10000 : ℝ) := by
  rw [a5_6_11]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_7_11 :
    em4Aq 5 7 (1 / 2 + ((16 / 5 : ℝ) : ℂ) * I) = ((3193647 / 6579328 : ℝ) : ℂ) + ((-14852279 / 64765260 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_7_11 : ‖em4Aq 5 7 (1 / 2 + ((16 / 5 : ℝ) : ℂ) * I)‖ ≤ (5369 / 10000 : ℝ) := by
  rw [a5_7_11]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_8_11 :
    em4Aq 5 8 (1 / 2 + ((16 / 5 : ℝ) : ℂ) * I) = ((31951513 / 68747264 : ℝ) : ℂ) + ((-30602279 / 96675840 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_8_11 : ‖em4Aq 5 8 (1 / 2 + ((16 / 5 : ℝ) : ℂ) * I)‖ ≤ (703 / 1250 : ℝ) := by
  rw [a5_8_11]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_9_11 :
    em4Aq 5 9 (1 / 2 + ((16 / 5 : ℝ) : ℂ) * I) = ((131521115 / 293652864 : ℝ) : ℂ) + ((-54719159 / 137649780 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_9_11 : ‖em4Aq 5 9 (1 / 2 + ((16 / 5 : ℝ) : ℂ) * I)‖ ≤ (5989 / 10000 : ℝ) := by
  rw [a5_9_11]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma hp4_5_11 :
    ‖(1 / 2 + ((16 / 5 : ℝ) : ℂ) * I) * (1 / 2 + ((16 / 5 : ℝ) : ℂ) * I + 1) *
      (1 / 2 + ((16 / 5 : ℝ) : ℂ) * I + 2) * (1 / 2 + ((16 / 5 : ℝ) : ℂ) * I + 3)‖ ≤ (27554 / 125 : ℝ) :=
  norm_P4_half_it_le (by norm_num) (by norm_num)

private lemma a5_6_12 :
    em4Aq 5 6 (1 / 2 + ((17 / 5 : ℝ) : ℂ) * I) = ((51351155 / 97956864 : ℝ) : ℂ) + ((-68678623 / 734676480 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_6_12 : ‖em4Aq 5 6 (1 / 2 + ((17 / 5 : ℝ) : ℂ) * I)‖ ≤ (213 / 400 : ℝ) := by
  rw [a5_6_12]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_7_12 :
    em4Aq 5 7 (1 / 2 + ((17 / 5 : ℝ) : ℂ) * I) = ((25711233 / 51850624 : ℝ) : ℂ) + ((-31777369 / 166662720 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_7_12 : ‖em4Aq 5 7 (1 / 2 + ((17 / 5 : ℝ) : ℂ) * I)‖ ≤ (5313 / 10000 : ℝ) := by
  rw [a5_7_12]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_8_12 :
    em4Aq 5 8 (1 / 2 + ((17 / 5 : ℝ) : ℂ) * I) = ((36787729 / 77398016 : ℝ) : ℂ) + ((-482113183 / 1741455360 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_8_12 : ‖em4Aq 5 8 (1 / 2 + ((17 / 5 : ℝ) : ℂ) * I)‖ ≤ (5501 / 10000 : ℝ) := by
  rw [a5_8_12]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma a5_9_12 :
    em4Aq 5 9 (1 / 2 + ((17 / 5 : ℝ) : ℂ) * I) = ((151708931 / 330604416 : ℝ) : ℂ) + ((-882944623 / 2479533120 : ℝ) : ℂ) * I := by
  rw [em4Aq_half_it_re_im (by norm_num) (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 1; congr 1; norm_num
private lemma ha5_9_12 : ‖em4Aq 5 9 (1 / 2 + ((17 / 5 : ℝ) : ℂ) * I)‖ ≤ (5809 / 10000 : ℝ) := by
  rw [a5_9_12]; exact norm_re_im_le (by norm_num) (by norm_num)

private lemma hp4_5_12 :
    ‖(1 / 2 + ((17 / 5 : ℝ) : ℂ) * I) * (1 / 2 + ((17 / 5 : ℝ) : ℂ) * I + 1) *
      (1 / 2 + ((17 / 5 : ℝ) : ℂ) * I + 2) * (1 / 2 + ((17 / 5 : ℝ) : ℂ) * I + 3)‖ ≤ (262987 / 1000 : ℝ) :=
  norm_P4_half_it_le (by norm_num) (by norm_num)

private lemma pt5_quad_0 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = (-1 : ℂ)) (h3 : χ 3 = (-1 : ℂ)) (h4 : χ 4 = (1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (0 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (0 : ℕ) * (1 / 5 : ℝ) : ℝ) = (1 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (0 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((1 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_0 cis5_3_0 cis5_4_0 cis5_6_0 cis5_7_0 cis5_8_0 cis5_9_0
    (B := (221 / 400 : ℝ)) ha5_6_0 ha5_7_0 ha5_8_0 ha5_9_0 hp4_5_0 ?_ (by norm_num)
  rw [a5_6_0, a5_7_0, a5_8_0, a5_9_0]
  refine mod5_Mapp_norm_ge_quad ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_quad_1 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = (-1 : ℂ)) (h3 : χ 3 = (-1 : ℂ)) (h4 : χ 4 = (1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (1 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (1 : ℕ) * (1 / 5 : ℝ) : ℝ) = (6 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (1 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((6 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_1 cis5_3_1 cis5_4_1 cis5_6_1 cis5_7_1 cis5_8_1 cis5_9_1
    (B := (6583 / 10000 : ℝ)) ha5_6_1 ha5_7_1 ha5_8_1 ha5_9_1 hp4_5_1 ?_ (by norm_num)
  rw [a5_6_1, a5_7_1, a5_8_1, a5_9_1]
  refine mod5_Mapp_norm_ge_quad ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_quad_2 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = (-1 : ℂ)) (h3 : χ 3 = (-1 : ℂ)) (h4 : χ 4 = (1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (2 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (2 : ℕ) * (1 / 5 : ℝ) : ℝ) = (7 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (2 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((7 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_2 cis5_3_2 cis5_4_2 cis5_6_2 cis5_7_2 cis5_8_2 cis5_9_2
    (B := (3863 / 5000 : ℝ)) ha5_6_2 ha5_7_2 ha5_8_2 ha5_9_2 hp4_5_2 ?_ (by norm_num)
  rw [a5_6_2, a5_7_2, a5_8_2, a5_9_2]
  refine mod5_Mapp_norm_ge_quad ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_quad_3 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = (-1 : ℂ)) (h3 : χ 3 = (-1 : ℂ)) (h4 : χ 4 = (1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (3 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (3 : ℕ) * (1 / 5 : ℝ) : ℝ) = (8 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (3 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((8 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_3 cis5_3_3 cis5_4_3 cis5_6_3 cis5_7_3 cis5_8_3 cis5_9_3
    (B := (2237 / 2500 : ℝ)) ha5_6_3 ha5_7_3 ha5_8_3 ha5_9_3 hp4_5_3 ?_ (by norm_num)
  rw [a5_6_3, a5_7_3, a5_8_3, a5_9_3]
  refine mod5_Mapp_norm_ge_quad ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_quad_4 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = (-1 : ℂ)) (h3 : χ 3 = (-1 : ℂ)) (h4 : χ 4 = (1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (4 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (4 : ℕ) * (1 / 5 : ℝ) : ℝ) = (9 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (4 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((9 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_4 cis5_3_4 cis5_4_4 cis5_6_4 cis5_7_4 cis5_8_4 cis5_9_4
    (B := (10241 / 10000 : ℝ)) ha5_6_4 ha5_7_4 ha5_8_4 ha5_9_4 hp4_5_4 ?_ (by norm_num)
  rw [a5_6_4, a5_7_4, a5_8_4, a5_9_4]
  refine mod5_Mapp_norm_ge_quad ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_quad_5 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = (-1 : ℂ)) (h3 : χ 3 = (-1 : ℂ)) (h4 : χ 4 = (1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (5 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (5 : ℕ) * (1 / 5 : ℝ) : ℝ) = (2 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (5 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((2 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_5 cis5_3_5 cis5_4_5 cis5_6_5 cis5_7_5 cis5_8_5 cis5_9_5
    (B := (11593 / 10000 : ℝ)) ha5_6_5 ha5_7_5 ha5_8_5 ha5_9_5 hp4_5_5 ?_ (by norm_num)
  rw [a5_6_5, a5_7_5, a5_8_5, a5_9_5]
  refine mod5_Mapp_norm_ge_quad ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_quad_6 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = (-1 : ℂ)) (h3 : χ 3 = (-1 : ℂ)) (h4 : χ 4 = (1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (6 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (6 : ℕ) * (1 / 5 : ℝ) : ℝ) = (11 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (6 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((11 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_6 cis5_3_6 cis5_4_6 cis5_6_6 cis5_7_6 cis5_8_6 cis5_9_6
    (B := (12989 / 10000 : ℝ)) ha5_6_6 ha5_7_6 ha5_8_6 ha5_9_6 hp4_5_6 ?_ (by norm_num)
  rw [a5_6_6, a5_7_6, a5_8_6, a5_9_6]
  refine mod5_Mapp_norm_ge_quad ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_quad_7 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = (-1 : ℂ)) (h3 : χ 3 = (-1 : ℂ)) (h4 : χ 4 = (1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (7 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (7 : ℕ) * (1 / 5 : ℝ) : ℝ) = (12 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (7 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((12 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_7 cis5_3_7 cis5_4_7 cis5_6_7 cis5_7_7 cis5_8_7 cis5_9_7
    (B := (14413 / 10000 : ℝ)) ha5_6_7 ha5_7_7 ha5_8_7 ha5_9_7 hp4_5_7 ?_ (by norm_num)
  rw [a5_6_7, a5_7_7, a5_8_7, a5_9_7]
  refine mod5_Mapp_norm_ge_quad ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_quad_8 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = (-1 : ℂ)) (h3 : χ 3 = (-1 : ℂ)) (h4 : χ 4 = (1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (8 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (8 : ℕ) * (1 / 5 : ℝ) : ℝ) = (13 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (8 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((13 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_8 cis5_3_8 cis5_4_8 cis5_6_8 cis5_7_8 cis5_8_8 cis5_9_8
    (B := (198 / 125 : ℝ)) ha5_6_8 ha5_7_8 ha5_8_8 ha5_9_8 hp4_5_8 ?_ (by norm_num)
  rw [a5_6_8, a5_7_8, a5_8_8, a5_9_8]
  refine mod5_Mapp_norm_ge_quad ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_quad_9 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = (-1 : ℂ)) (h3 : χ 3 = (-1 : ℂ)) (h4 : χ 4 = (1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (9 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (9 : ℕ) * (1 / 5 : ℝ) : ℝ) = (14 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (9 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((14 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_9 cis5_3_9 cis5_4_9 cis5_6_9 cis5_7_9 cis5_8_9 cis5_9_9
    (B := (3449 / 2000 : ℝ)) ha5_6_9 ha5_7_9 ha5_8_9 ha5_9_9 hp4_5_9 ?_ (by norm_num)
  rw [a5_6_9, a5_7_9, a5_8_9, a5_9_9]
  refine mod5_Mapp_norm_ge_quad ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_quad_10 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = (-1 : ℂ)) (h3 : χ 3 = (-1 : ℂ)) (h4 : χ 4 = (1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (10 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (10 : ℕ) * (1 / 5 : ℝ) : ℝ) = (3 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (10 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((3 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_10 cis5_3_10 cis5_4_10 cis5_6_10 cis5_7_10 cis5_8_10 cis5_9_10
    (B := (18599 / 10000 : ℝ)) ha5_6_10 ha5_7_10 ha5_8_10 ha5_9_10 hp4_5_10 ?_ (by norm_num)
  rw [a5_6_10, a5_7_10, a5_8_10, a5_9_10]
  refine mod5_Mapp_norm_ge_quad ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_quad_11 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = (-1 : ℂ)) (h3 : χ 3 = (-1 : ℂ)) (h4 : χ 4 = (1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (11 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (11 : ℕ) * (1 / 5 : ℝ) : ℝ) = (16 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (11 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((16 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_11 cis5_3_11 cis5_4_11 cis5_6_11 cis5_7_11 cis5_8_11 cis5_9_11
    (B := (19867 / 10000 : ℝ)) ha5_6_11 ha5_7_11 ha5_8_11 ha5_9_11 hp4_5_11 ?_ (by norm_num)
  rw [a5_6_11, a5_7_11, a5_8_11, a5_9_11]
  refine mod5_Mapp_norm_ge_quad ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_quad_12 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = (-1 : ℂ)) (h3 : χ 3 = (-1 : ℂ)) (h4 : χ 4 = (1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (12 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (12 : ℕ) * (1 / 5 : ℝ) : ℝ) = (17 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (12 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((17 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_12 cis5_3_12 cis5_4_12 cis5_6_12 cis5_7_12 cis5_8_12 cis5_9_12
    (B := (21013 / 10000 : ℝ)) ha5_6_12 ha5_7_12 ha5_8_12 ha5_9_12 hp4_5_12 ?_ (by norm_num)
  rw [a5_6_12, a5_7_12, a5_8_12, a5_9_12]
  refine mod5_Mapp_norm_ge_quad ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_I_0 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = I) (h3 : χ 3 = (-I)) (h4 : χ 4 = (-1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (0 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (0 : ℕ) * (1 / 5 : ℝ) : ℝ) = (1 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (0 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((1 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_0 cis5_3_0 cis5_4_0 cis5_6_0 cis5_7_0 cis5_8_0 cis5_9_0
    (B := (10377 / 10000 : ℝ)) ha5_6_0 ha5_7_0 ha5_8_0 ha5_9_0 hp4_5_0 ?_ (by norm_num)
  rw [a5_6_0, a5_7_0, a5_8_0, a5_9_0]
  refine mod5_Mapp_norm_ge_I ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_I_1 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = I) (h3 : χ 3 = (-I)) (h4 : χ 4 = (-1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (1 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (1 : ℕ) * (1 / 5 : ℝ) : ℝ) = (6 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (1 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((6 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_1 cis5_3_1 cis5_4_1 cis5_6_1 cis5_7_1 cis5_8_1 cis5_9_1
    (B := (701 / 625 : ℝ)) ha5_6_1 ha5_7_1 ha5_8_1 ha5_9_1 hp4_5_1 ?_ (by norm_num)
  rw [a5_6_1, a5_7_1, a5_8_1, a5_9_1]
  refine mod5_Mapp_norm_ge_I ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_I_2 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = I) (h3 : χ 3 = (-I)) (h4 : χ 4 = (-1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (2 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (2 : ℕ) * (1 / 5 : ℝ) : ℝ) = (7 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (2 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((7 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_2 cis5_3_2 cis5_4_2 cis5_6_2 cis5_7_2 cis5_8_2 cis5_9_2
    (B := (6067 / 5000 : ℝ)) ha5_6_2 ha5_7_2 ha5_8_2 ha5_9_2 hp4_5_2 ?_ (by norm_num)
  rw [a5_6_2, a5_7_2, a5_8_2, a5_9_2]
  refine mod5_Mapp_norm_ge_I ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_I_3 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = I) (h3 : χ 3 = (-I)) (h4 : χ 4 = (-1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (3 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (3 : ℕ) * (1 / 5 : ℝ) : ℝ) = (8 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (3 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((8 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_3 cis5_3_3 cis5_4_3 cis5_6_3 cis5_7_3 cis5_8_3 cis5_9_3
    (B := (13111 / 10000 : ℝ)) ha5_6_3 ha5_7_3 ha5_8_3 ha5_9_3 hp4_5_3 ?_ (by norm_num)
  rw [a5_6_3, a5_7_3, a5_8_3, a5_9_3]
  refine mod5_Mapp_norm_ge_I ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_I_4 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = I) (h3 : χ 3 = (-I)) (h4 : χ 4 = (-1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (4 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (4 : ℕ) * (1 / 5 : ℝ) : ℝ) = (9 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (4 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((9 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_4 cis5_3_4 cis5_4_4 cis5_6_4 cis5_7_4 cis5_8_4 cis5_9_4
    (B := (113 / 80 : ℝ)) ha5_6_4 ha5_7_4 ha5_8_4 ha5_9_4 hp4_5_4 ?_ (by norm_num)
  rw [a5_6_4, a5_7_4, a5_8_4, a5_9_4]
  refine mod5_Mapp_norm_ge_I ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_I_5 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = I) (h3 : χ 3 = (-I)) (h4 : χ 4 = (-1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (5 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (5 : ℕ) * (1 / 5 : ℝ) : ℝ) = (2 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (5 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((2 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_5 cis5_3_5 cis5_4_5 cis5_6_5 cis5_7_5 cis5_8_5 cis5_9_5
    (B := (15153 / 10000 : ℝ)) ha5_6_5 ha5_7_5 ha5_8_5 ha5_9_5 hp4_5_5 ?_ (by norm_num)
  rw [a5_6_5, a5_7_5, a5_8_5, a5_9_5]
  refine mod5_Mapp_norm_ge_I ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_I_6 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = I) (h3 : χ 3 = (-I)) (h4 : χ 4 = (-1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (6 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (6 : ℕ) * (1 / 5 : ℝ) : ℝ) = (11 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (6 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((11 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_6 cis5_3_6 cis5_4_6 cis5_6_6 cis5_7_6 cis5_8_6 cis5_9_6
    (B := (1617 / 1000 : ℝ)) ha5_6_6 ha5_7_6 ha5_8_6 ha5_9_6 hp4_5_6 ?_ (by norm_num)
  rw [a5_6_6, a5_7_6, a5_8_6, a5_9_6]
  refine mod5_Mapp_norm_ge_I ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_I_7 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = I) (h3 : χ 3 = (-I)) (h4 : χ 4 = (-1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (7 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (7 : ℕ) * (1 / 5 : ℝ) : ℝ) = (12 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (7 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((12 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_7 cis5_3_7 cis5_4_7 cis5_6_7 cis5_7_7 cis5_8_7 cis5_9_7
    (B := (17149 / 10000 : ℝ)) ha5_6_7 ha5_7_7 ha5_8_7 ha5_9_7 hp4_5_7 ?_ (by norm_num)
  rw [a5_6_7, a5_7_7, a5_8_7, a5_9_7]
  refine mod5_Mapp_norm_ge_I ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_I_8 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = I) (h3 : χ 3 = (-I)) (h4 : χ 4 = (-1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (8 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (8 : ℕ) * (1 / 5 : ℝ) : ℝ) = (13 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (8 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((13 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_8 cis5_3_8 cis5_4_8 cis5_6_8 cis5_7_8 cis5_8_8 cis5_9_8
    (B := (9031 / 5000 : ℝ)) ha5_6_8 ha5_7_8 ha5_8_8 ha5_9_8 hp4_5_8 ?_ (by norm_num)
  rw [a5_6_8, a5_7_8, a5_8_8, a5_9_8]
  refine mod5_Mapp_norm_ge_I ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_I_9 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = I) (h3 : χ 3 = (-I)) (h4 : χ 4 = (-1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (9 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (9 : ℕ) * (1 / 5 : ℝ) : ℝ) = (14 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (9 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((14 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_9 cis5_3_9 cis5_4_9 cis5_6_9 cis5_7_9 cis5_8_9 cis5_9_9
    (B := (236 / 125 : ℝ)) ha5_6_9 ha5_7_9 ha5_8_9 ha5_9_9 hp4_5_9 ?_ (by norm_num)
  rw [a5_6_9, a5_7_9, a5_8_9, a5_9_9]
  refine mod5_Mapp_norm_ge_I ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_I_10 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = I) (h3 : χ 3 = (-I)) (h4 : χ 4 = (-1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (10 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (10 : ℕ) * (1 / 5 : ℝ) : ℝ) = (3 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (10 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((3 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_10 cis5_3_10 cis5_4_10 cis5_6_10 cis5_7_10 cis5_8_10 cis5_9_10
    (B := (4893 / 2500 : ℝ)) ha5_6_10 ha5_7_10 ha5_8_10 ha5_9_10 hp4_5_10 ?_ (by norm_num)
  rw [a5_6_10, a5_7_10, a5_8_10, a5_9_10]
  refine mod5_Mapp_norm_ge_I ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_I_11 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = I) (h3 : χ 3 = (-I)) (h4 : χ 4 = (-1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (11 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (11 : ℕ) * (1 / 5 : ℝ) : ℝ) = (16 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (11 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((16 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_11 cis5_3_11 cis5_4_11 cis5_6_11 cis5_7_11 cis5_8_11 cis5_9_11
    (B := (20107 / 10000 : ℝ)) ha5_6_11 ha5_7_11 ha5_8_11 ha5_9_11 hp4_5_11 ?_ (by norm_num)
  rw [a5_6_11, a5_7_11, a5_8_11, a5_9_11]
  refine mod5_Mapp_norm_ge_I ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_I_12 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = I) (h3 : χ 3 = (-I)) (h4 : χ 4 = (-1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (12 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (12 : ℕ) * (1 / 5 : ℝ) : ℝ) = (17 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (12 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((17 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_12 cis5_3_12 cis5_4_12 cis5_6_12 cis5_7_12 cis5_8_12 cis5_9_12
    (B := (20457 / 10000 : ℝ)) ha5_6_12 ha5_7_12 ha5_8_12 ha5_9_12 hp4_5_12 ?_ (by norm_num)
  rw [a5_6_12, a5_7_12, a5_8_12, a5_9_12]
  refine mod5_Mapp_norm_ge_I ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_mI_0 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = (-I)) (h3 : χ 3 = I) (h4 : χ 4 = (-1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (0 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (0 : ℕ) * (1 / 5 : ℝ) : ℝ) = (1 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (0 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((1 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_0 cis5_3_0 cis5_4_0 cis5_6_0 cis5_7_0 cis5_8_0 cis5_9_0
    (B := (2149 / 2500 : ℝ)) ha5_6_0 ha5_7_0 ha5_8_0 ha5_9_0 hp4_5_0 ?_ (by norm_num)
  rw [a5_6_0, a5_7_0, a5_8_0, a5_9_0]
  refine mod5_Mapp_norm_ge_mI ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_mI_1 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = (-I)) (h3 : χ 3 = I) (h4 : χ 4 = (-1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (1 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (1 : ℕ) * (1 / 5 : ℝ) : ℝ) = (6 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (1 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((6 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_1 cis5_3_1 cis5_4_1 cis5_6_1 cis5_7_1 cis5_8_1 cis5_9_1
    (B := (1783 / 2000 : ℝ)) ha5_6_1 ha5_7_1 ha5_8_1 ha5_9_1 hp4_5_1 ?_ (by norm_num)
  rw [a5_6_1, a5_7_1, a5_8_1, a5_9_1]
  refine mod5_Mapp_norm_ge_mI ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_mI_2 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = (-I)) (h3 : χ 3 = I) (h4 : χ 4 = (-1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (2 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (2 : ℕ) * (1 / 5 : ℝ) : ℝ) = (7 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (2 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((7 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_2 cis5_3_2 cis5_4_2 cis5_6_2 cis5_7_2 cis5_8_2 cis5_9_2
    (B := (9231 / 10000 : ℝ)) ha5_6_2 ha5_7_2 ha5_8_2 ha5_9_2 hp4_5_2 ?_ (by norm_num)
  rw [a5_6_2, a5_7_2, a5_8_2, a5_9_2]
  refine mod5_Mapp_norm_ge_mI ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_mI_3 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = (-I)) (h3 : χ 3 = I) (h4 : χ 4 = (-1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (3 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (3 : ℕ) * (1 / 5 : ℝ) : ℝ) = (8 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (3 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((8 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_3 cis5_3_3 cis5_4_3 cis5_6_3 cis5_7_3 cis5_8_3 cis5_9_3
    (B := (9519 / 10000 : ℝ)) ha5_6_3 ha5_7_3 ha5_8_3 ha5_9_3 hp4_5_3 ?_ (by norm_num)
  rw [a5_6_3, a5_7_3, a5_8_3, a5_9_3]
  refine mod5_Mapp_norm_ge_mI ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_mI_4 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = (-I)) (h3 : χ 3 = I) (h4 : χ 4 = (-1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (4 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (4 : ℕ) * (1 / 5 : ℝ) : ℝ) = (9 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (4 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((9 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_4 cis5_3_4 cis5_4_4 cis5_6_4 cis5_7_4 cis5_8_4 cis5_9_4
    (B := (9749 / 10000 : ℝ)) ha5_6_4 ha5_7_4 ha5_8_4 ha5_9_4 hp4_5_4 ?_ (by norm_num)
  rw [a5_6_4, a5_7_4, a5_8_4, a5_9_4]
  refine mod5_Mapp_norm_ge_mI ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_mI_5 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = (-I)) (h3 : χ 3 = I) (h4 : χ 4 = (-1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (5 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (5 : ℕ) * (1 / 5 : ℝ) : ℝ) = (2 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (5 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((2 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_5 cis5_3_5 cis5_4_5 cis5_6_5 cis5_7_5 cis5_8_5 cis5_9_5
    (B := (1979 / 2000 : ℝ)) ha5_6_5 ha5_7_5 ha5_8_5 ha5_9_5 hp4_5_5 ?_ (by norm_num)
  rw [a5_6_5, a5_7_5, a5_8_5, a5_9_5]
  refine mod5_Mapp_norm_ge_mI ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_mI_6 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = (-I)) (h3 : χ 3 = I) (h4 : χ 4 = (-1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (6 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (6 : ℕ) * (1 / 5 : ℝ) : ℝ) = (11 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (6 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((11 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_6 cis5_3_6 cis5_4_6 cis5_6_6 cis5_7_6 cis5_8_6 cis5_9_6
    (B := (9931 / 10000 : ℝ)) ha5_6_6 ha5_7_6 ha5_8_6 ha5_9_6 hp4_5_6 ?_ (by norm_num)
  rw [a5_6_6, a5_7_6, a5_8_6, a5_9_6]
  refine mod5_Mapp_norm_ge_mI ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_mI_7 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = (-I)) (h3 : χ 3 = I) (h4 : χ 4 = (-1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (7 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (7 : ℕ) * (1 / 5 : ℝ) : ℝ) = (12 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (7 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((12 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_7 cis5_3_7 cis5_4_7 cis5_6_7 cis5_7_7 cis5_8_7 cis5_9_7
    (B := (9829 / 10000 : ℝ)) ha5_6_7 ha5_7_7 ha5_8_7 ha5_9_7 hp4_5_7 ?_ (by norm_num)
  rw [a5_6_7, a5_7_7, a5_8_7, a5_9_7]
  refine mod5_Mapp_norm_ge_mI ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_mI_8 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = (-I)) (h3 : χ 3 = I) (h4 : χ 4 = (-1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (8 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (8 : ℕ) * (1 / 5 : ℝ) : ℝ) = (13 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (8 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((13 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_8 cis5_3_8 cis5_4_8 cis5_6_8 cis5_7_8 cis5_8_8 cis5_9_8
    (B := (9563 / 10000 : ℝ)) ha5_6_8 ha5_7_8 ha5_8_8 ha5_9_8 hp4_5_8 ?_ (by norm_num)
  rw [a5_6_8, a5_7_8, a5_8_8, a5_9_8]
  refine mod5_Mapp_norm_ge_mI ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_mI_9 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = (-I)) (h3 : χ 3 = I) (h4 : χ 4 = (-1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (9 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (9 : ℕ) * (1 / 5 : ℝ) : ℝ) = (14 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (9 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((14 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_9 cis5_3_9 cis5_4_9 cis5_6_9 cis5_7_9 cis5_8_9 cis5_9_9
    (B := (9109 / 10000 : ℝ)) ha5_6_9 ha5_7_9 ha5_8_9 ha5_9_9 hp4_5_9 ?_ (by norm_num)
  rw [a5_6_9, a5_7_9, a5_8_9, a5_9_9]
  refine mod5_Mapp_norm_ge_mI ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_mI_10 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = (-I)) (h3 : χ 3 = I) (h4 : χ 4 = (-1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (10 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (10 : ℕ) * (1 / 5 : ℝ) : ℝ) = (3 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (10 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((3 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_10 cis5_3_10 cis5_4_10 cis5_6_10 cis5_7_10 cis5_8_10 cis5_9_10
    (B := (2111 / 2500 : ℝ)) ha5_6_10 ha5_7_10 ha5_8_10 ha5_9_10 hp4_5_10 ?_ (by norm_num)
  rw [a5_6_10, a5_7_10, a5_8_10, a5_9_10]
  refine mod5_Mapp_norm_ge_mI ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_mI_11 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = (-I)) (h3 : χ 3 = I) (h4 : χ 4 = (-1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (11 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (11 : ℕ) * (1 / 5 : ℝ) : ℝ) = (16 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (11 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((16 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_11 cis5_3_11 cis5_4_11 cis5_6_11 cis5_7_11 cis5_8_11 cis5_9_11
    (B := (7549 / 10000 : ℝ)) ha5_6_11 ha5_7_11 ha5_8_11 ha5_9_11 hp4_5_11 ?_ (by norm_num)
  rw [a5_6_11, a5_7_11, a5_8_11, a5_9_11]
  refine mod5_Mapp_norm_ge_mI ?_ ?_
  · norm_num
  · norm_num

private lemma pt5_mI_12 (χ : DirichletCharacter ℂ 5)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (h2 : χ 2 = (-I)) (h3 : χ 3 = I) (h4 : χ 4 = (-1 : ℂ)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + (12 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  have ht_eq : (1 + (12 : ℕ) * (1 / 5 : ℝ) : ℝ) = (17 / 5 : ℝ) := by norm_num
  rw [show (1 / 2 : ℂ) + ((1 + (12 : ℕ) * (1 / 5 : ℝ) : ℝ) : ℂ) * I = 1 / 2 + ((17 / 5 : ℝ) : ℂ) * I by push_cast [ht_eq]; ring]
  refine mod5_grid_point_step χ h0 h1 h2 h3 h4 (by simp) (by simp) (by simp) (by norm_num)
    cis5_2_12 cis5_3_12 cis5_4_12 cis5_6_12 cis5_7_12 cis5_8_12 cis5_9_12
    (B := (6407 / 10000 : ℝ)) ha5_6_12 ha5_7_12 ha5_8_12 ha5_9_12 hp4_5_12 ?_ (by norm_num)
  rw [a5_6_12, a5_7_12, a5_8_12, a5_9_12]
  refine mod5_Mapp_norm_ge_mI ?_ ?_
  · norm_num
  · norm_num

end LineGrid5Helpers

variable {q : ℕ} [NeZero q] in
theorem solution (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 5) :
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
  have hk_lt : k < 13 := by
    by_contra hge
    have hk13 : (13 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_not_gt hge
    linarith
  rcases prim_mod5 χ hχ with ⟨h0, h1, (⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩)⟩
  · interval_cases k
    · exact pt5_quad_0 χ h0 h1 h2 h3 h4
    · exact pt5_quad_1 χ h0 h1 h2 h3 h4
    · exact pt5_quad_2 χ h0 h1 h2 h3 h4
    · exact pt5_quad_3 χ h0 h1 h2 h3 h4
    · exact pt5_quad_4 χ h0 h1 h2 h3 h4
    · exact pt5_quad_5 χ h0 h1 h2 h3 h4
    · exact pt5_quad_6 χ h0 h1 h2 h3 h4
    · exact pt5_quad_7 χ h0 h1 h2 h3 h4
    · exact pt5_quad_8 χ h0 h1 h2 h3 h4
    · exact pt5_quad_9 χ h0 h1 h2 h3 h4
    · exact pt5_quad_10 χ h0 h1 h2 h3 h4
    · exact pt5_quad_11 χ h0 h1 h2 h3 h4
    · exact pt5_quad_12 χ h0 h1 h2 h3 h4
  · interval_cases k
    · exact pt5_I_0 χ h0 h1 h2 h3 h4
    · exact pt5_I_1 χ h0 h1 h2 h3 h4
    · exact pt5_I_2 χ h0 h1 h2 h3 h4
    · exact pt5_I_3 χ h0 h1 h2 h3 h4
    · exact pt5_I_4 χ h0 h1 h2 h3 h4
    · exact pt5_I_5 χ h0 h1 h2 h3 h4
    · exact pt5_I_6 χ h0 h1 h2 h3 h4
    · exact pt5_I_7 χ h0 h1 h2 h3 h4
    · exact pt5_I_8 χ h0 h1 h2 h3 h4
    · exact pt5_I_9 χ h0 h1 h2 h3 h4
    · exact pt5_I_10 χ h0 h1 h2 h3 h4
    · exact pt5_I_11 χ h0 h1 h2 h3 h4
    · exact pt5_I_12 χ h0 h1 h2 h3 h4
  · interval_cases k
    · exact pt5_mI_0 χ h0 h1 h2 h3 h4
    · exact pt5_mI_1 χ h0 h1 h2 h3 h4
    · exact pt5_mI_2 χ h0 h1 h2 h3 h4
    · exact pt5_mI_3 χ h0 h1 h2 h3 h4
    · exact pt5_mI_4 χ h0 h1 h2 h3 h4
    · exact pt5_mI_5 χ h0 h1 h2 h3 h4
    · exact pt5_mI_6 χ h0 h1 h2 h3 h4
    · exact pt5_mI_7 χ h0 h1 h2 h3 h4
    · exact pt5_mI_8 χ h0 h1 h2 h3 h4
    · exact pt5_mI_9 χ h0 h1 h2 h3 h4
    · exact pt5_mI_10 χ h0 h1 h2 h3 h4
    · exact pt5_mI_11 χ h0 h1 h2 h3 h4
    · exact pt5_mI_12 χ h0 h1 h2 h3 h4
