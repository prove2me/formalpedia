-- Prove2me | solution 1 for FiniteEnergyPlane.integral_omega0_polarSector_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T16:12:35.435797+00:00
-- url     : https://prove2.me/submissions/c0440f60-3fca-4ed5-a2ea-8199cb589e42

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Mathlib
import Theorems.hex_c2.hex_e7.Thm_FiniteEnergyPlane_integral_omega0_polarSector_eq
import Theorems.hex_90.hex_c6.Thm_FiniteEnergyPlane_abs_omega0_le



namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff Real

theorem gbb3f_abs_liouville_le {n : ℕ} (x v : V n) : |liouville x v| ≤ (n + 1) * ‖x‖ * ‖v‖ := by
  unfold liouville
  rw [abs_div, abs_two]
  have := abs_omega0_le x v
  linarith

theorem gbb3f_continuousOn_omega0 {n : ℕ} {s : Set ℂ} {A B : ℂ → V n} (hA : ContinuousOn A s)
    (hB : ContinuousOn B s) : ContinuousOn (fun z => omega0 (A z) (B z)) s := by
  unfold omega0 dot
  refine continuousOn_finset_sum _ fun k _ => ?_
  refine ContinuousOn.mul ?_ ((continuous_apply k).comp_continuousOn hB)
  unfold j0
  split_ifs
  · exact ((continuous_apply _).comp_continuousOn hA).neg
  · exact (continuous_apply _).comp_continuousOn hA

theorem gbb3f_hasDerivAt_ccwLoop_t (R t : ℝ) :
    HasDerivAt (fun t => ccwLoop R t) (R * ((2 * π : ℝ) * Complex.I *
      Complex.exp ((2 * π * t : ℝ) * Complex.I))) t := by
  unfold ccwLoop
  refine HasDerivAt.const_mul _ ?_
  have h1 : HasDerivAt (fun t : ℝ => ((2 * π * t : ℝ) : ℂ) * Complex.I) ((2 * π : ℝ) * Complex.I) t := by
    have := ((hasDerivAt_id t).const_mul (2 * π)).ofReal_comp.mul_const Complex.I
    simpa using this
  refine h1.cexp.congr_deriv ?_
  ring

theorem gbb3f_hasDerivAt_ccwLoop_r (R t : ℝ) :
    HasDerivAt (fun R => ccwLoop R t) (Complex.exp ((2 * π * t : ℝ) * Complex.I)) R := by
  unfold ccwLoop
  have := (hasDerivAt_id R).ofReal_comp.mul_const (Complex.exp ((2 * π * t : ℝ) * Complex.I))
  simpa using this

theorem gbb3f_norm_ccwLoop (R t : ℝ) : ‖ccwLoop R t‖ = |R| := by
  rw [ccwLoop, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem integral_omega0_polarSector_le_aux {n : ℕ} (W : ℂ → V n)
    (hW : ContDiffOn ℝ 2 W (closedBall 0 1)) (r₁ θ₁ θ₂ B M : ℝ) (hr₁ : 0 < r₁) (hr₁₁ : r₁ < 1)
    (hθ : θ₁ < θ₂) (hθ₁ : θ₂ ≤ θ₁ + 1)
    (hB : ∀ z ∈ (fun θ => ccwLoop r₁ θ) '' Icc θ₁ θ₂ ∪ (fun ρ => ccwLoop ρ θ₁) '' Icc r₁ 1 ∪
      (fun ρ => ccwLoop ρ θ₂) '' Icc r₁ 1, ‖W z‖ ≤ B)
    (hM : ∀ z ∈ (fun θ => ccwLoop r₁ θ) '' Icc θ₁ θ₂ ∪ (fun ρ => ccwLoop ρ θ₁) '' Icc r₁ 1 ∪
      (fun ρ => ccwLoop ρ θ₂) '' Icc r₁ 1, ‖fderivWithin ℝ W (closedBall 0 1) z‖ ≤ M) :
    IntegrableOn (fun z => omega0 (ds W z) (dt W z))
        ((fun p : ℝ × ℝ => ccwLoop p.1 p.2) '' (Ioo r₁ 1 ×ˢ Ioo θ₁ θ₂)) ∧
    ∫ z in (fun p : ℝ × ℝ => ccwLoop p.1 p.2) '' (Ioo r₁ 1 ×ˢ Ioo θ₁ θ₂),
        omega0 (ds W z) (dt W z) ≤
      (∫ θ in θ₁..θ₂, liouville (W (ccwLoop 1 θ)) (deriv (fun t => W (ccwLoop 1 t)) θ)) +
        (2 * n + 2) * B * M * (2 * π * (θ₂ - θ₁) + 2 * (1 - r₁)) := by
  set A := (fun p : ℝ × ℝ => ccwLoop p.1 p.2) '' (Ioo r₁ 1 ×ˢ Ioo θ₁ θ₂) with hAdef
  have hDU : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
  have hAball : A ⊆ ball (0 : ℂ) 1 := by
    rintro z ⟨p, ⟨hp1, -⟩, rfl⟩
    rw [mem_ball_zero_iff, gbb3f_norm_ccwLoop, abs_of_pos (by linarith [hp1.1])]
    exact hp1.2
  -- derivatives inside the disk
  have hfd : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ W z = fderivWithin ℝ W (closedBall 0 1) z := fun z hz =>
    (fderivWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)).symm
  have hdiff : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ W z := fun z hz =>
    ((hW z (ball_subset_closedBall hz)).contDiffAt
      (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)).differentiableAt
      (by simp)
  obtain ⟨MW, hMW⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hW.continuousOn_fderivWithin hDU (by simp))
  -- integrability
  have hint : IntegrableOn (fun z => omega0 (ds W z) (dt W z)) A := by
    have hc : ContinuousOn (fderiv ℝ W) (ball 0 1) :=
      (hW.mono ball_subset_closedBall).continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
    have hcont : ContinuousOn (fun z => omega0 (ds W z) (dt W z)) (ball 0 1) :=
      gbb3f_continuousOn_omega0 (hc.clm_apply continuousOn_const)
        (hc.clm_apply continuousOn_const)
    haveI : IsFiniteMeasure (volume.restrict A) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hAball).trans_lt measure_ball_lt_top⟩
    refine Integrable.of_bound ((hcont.aestronglyMeasurable measurableSet_ball).mono_measure
      (Measure.restrict_mono hAball le_rfl)) ((2 * n + 2) * (MW * 1) * (MW * 1)) ?_
    refine ae_restrict_of_ae_restrict_of_subset hAball
      (ae_restrict_of_forall_mem measurableSet_ball fun z hz => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_omega0_le _ _).trans ?_
    have h1 : ‖ds W z‖ ≤ MW * 1 := by
      unfold ds; rw [hfd z hz]
      exact ((fderivWithin ℝ W (closedBall 0 1) z).le_opNorm 1).trans
        (by rw [norm_one]; gcongr; exact hMW z (ball_subset_closedBall hz))
    have h2 : ‖dt W z‖ ≤ MW * 1 := by
      unfold dt; rw [hfd z hz]
      exact ((fderivWithin ℝ W (closedBall 0 1) z).le_opNorm Complex.I).trans
        (by rw [Complex.norm_I]; gcongr; exact hMW z (ball_subset_closedBall hz))
    have h0 : (0 : ℝ) ≤ 2 * n + 2 := by positivity
    have hMW0 : 0 ≤ MW * 1 := (norm_nonneg _).trans h1
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 h0) h2 (norm_nonneg _) (mul_nonneg h0 hMW0)
  refine ⟨hint, ?_⟩
  rw [integral_omega0_polarSector_eq W hW r₁ θ₁ θ₂ hr₁ hr₁₁ hθ hθ₁]
  -- bounds on the three remaining boundary terms
  have hσ1 : ∀ θ ∈ Icc θ₁ θ₂, ccwLoop r₁ θ ∈ (fun θ => ccwLoop r₁ θ) '' Icc θ₁ θ₂ ∪
      (fun ρ => ccwLoop ρ θ₁) '' Icc r₁ 1 ∪ (fun ρ => ccwLoop ρ θ₂) '' Icc r₁ 1 := fun θ hθ =>
    Or.inl (Or.inl ⟨θ, hθ, rfl⟩)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ (hσ1 θ₁ ⟨le_rfl, hθ.le⟩))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (hσ1 θ₁ ⟨le_rfl, hθ.le⟩))
  have hinner : |∫ θ in θ₁..θ₂, liouville (W (ccwLoop r₁ θ)) (deriv (fun t => W (ccwLoop r₁ t)) θ)|
      ≤ (n + 1) * B * (M * (2 * π * r₁)) * (θ₂ - θ₁) := by
    rw [← Real.norm_eq_abs]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := θ₁) (b := θ₂)
      (C := (n + 1) * B * (M * (2 * π * r₁)))
      (f := fun θ => liouville (W (ccwLoop r₁ θ)) (deriv (fun t => W (ccwLoop r₁ t)) θ)) ?_
    · rwa [abs_of_pos (by linarith)] at this
    intro θ hθ'
    rw [uIoc_of_le hθ.le] at hθ'
    have hθI : θ ∈ Icc θ₁ θ₂ := ⟨hθ'.1.le, hθ'.2⟩
    have hz : ccwLoop r₁ θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, gbb3f_norm_ccwLoop, abs_of_pos hr₁]; exact hr₁₁
    have hder : deriv (fun t => W (ccwLoop r₁ t)) θ = fderiv ℝ W (ccwLoop r₁ θ)
        (r₁ * ((2 * π : ℝ) * Complex.I * Complex.exp ((2 * π * θ : ℝ) * Complex.I))) :=
      ((hdiff _ hz).hasFDerivAt.comp_hasDerivAt θ (gbb3f_hasDerivAt_ccwLoop_t r₁ θ)).deriv
    rw [Real.norm_eq_abs, hder, hfd _ hz]
    refine (gbb3f_abs_liouville_le _ _).trans ?_
    have hv : ‖(r₁ : ℂ) * ((2 * π : ℝ) * Complex.I * Complex.exp ((2 * π * θ : ℝ) * Complex.I))‖
        = 2 * π * r₁ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I,
        Complex.norm_exp_ofReal_mul_I, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr₁,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]; ring
    have h1 := ((fderivWithin ℝ W (closedBall 0 1) (ccwLoop r₁ θ)).le_opNorm
      ((r₁ : ℂ) * ((2 * π : ℝ) * Complex.I * Complex.exp ((2 * π * θ : ℝ) * Complex.I))))
    rw [hv] at h1
    have h2 := hM _ (hσ1 θ hθI)
    have h3 := hB _ (hσ1 θ hθI)
    have h4 : ‖fderivWithin ℝ W (closedBall 0 1) (ccwLoop r₁ θ)
        ((r₁ : ℂ) * ((2 * π : ℝ) * Complex.I * Complex.exp ((2 * π * θ : ℝ) * Complex.I)))‖
        ≤ M * (2 * π * r₁) :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    gcongr
  have hside : ∀ θ, (θ = θ₁ ∨ θ = θ₂) →
      |∫ ρ in r₁..1, liouville (W (ccwLoop ρ θ)) (deriv (fun s => W (ccwLoop s θ)) ρ)|
        ≤ (n + 1) * B * M * (1 - r₁) := by
    intro θ hθj
    have hσ : ∀ ρ ∈ Icc r₁ 1, ccwLoop ρ θ ∈ (fun θ => ccwLoop r₁ θ) '' Icc θ₁ θ₂ ∪
        (fun ρ => ccwLoop ρ θ₁) '' Icc r₁ 1 ∪ (fun ρ => ccwLoop ρ θ₂) '' Icc r₁ 1 := by
      intro ρ hρ
      rcases hθj with rfl | rfl
      · exact Or.inl (Or.inr ⟨ρ, hρ, rfl⟩)
      · exact Or.inr ⟨ρ, hρ, rfl⟩
    rw [← Real.norm_eq_abs]
    have := intervalIntegral.norm_integral_le_of_norm_le (a := r₁) (b := 1) hr₁₁.le
      (g := fun _ => (n + 1) * B * M)
      (f := fun ρ => liouville (W (ccwLoop ρ θ)) (deriv (fun s => W (ccwLoop s θ)) ρ)) ?_
      (intervalIntegrable_const (μ := volume))
    · rw [intervalIntegral.integral_const, smul_eq_mul] at this
      exact this.trans_eq (by ring)
    filter_upwards [(Set.countable_singleton (1 : ℝ)).ae_notMem volume] with ρ hρ1 hρ
    have hρ1' : ρ < 1 := lt_of_le_of_ne hρ.2 hρ1
    have hz : ccwLoop ρ θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, gbb3f_norm_ccwLoop, abs_of_pos (by linarith [hρ.1])]; exact hρ1'
    have hder : deriv (fun s => W (ccwLoop s θ)) ρ = fderiv ℝ W (ccwLoop ρ θ)
        (Complex.exp ((2 * π * θ : ℝ) * Complex.I)) :=
      ((hdiff _ hz).hasFDerivAt.comp_hasDerivAt ρ (gbb3f_hasDerivAt_ccwLoop_r ρ θ)).deriv
    rw [Real.norm_eq_abs, hder, hfd _ hz]
    refine (gbb3f_abs_liouville_le _ _).trans ?_
    have h1 := ((fderivWithin ℝ W (closedBall 0 1) (ccwLoop ρ θ)).le_opNorm
      (Complex.exp ((2 * π * θ : ℝ) * Complex.I)))
    rw [Complex.norm_exp_ofReal_mul_I, mul_one] at h1
    have hρI : ρ ∈ Icc r₁ 1 := ⟨hρ.1.le, hρ.2⟩
    have h2 := hM _ (hσ ρ hρI)
    have h3 := hB _ (hσ ρ hρI)
    gcongr
    exact h1.trans h2
  have hi := hinner
  have hs1 := hside θ₁ (Or.inl rfl)
  have hs2 := hside θ₂ (Or.inr rfl)
  set O := ∫ θ in θ₁..θ₂, liouville (W (ccwLoop 1 θ)) (deriv (fun t => W (ccwLoop 1 t)) θ)
  set I₁ := ∫ θ in θ₁..θ₂, liouville (W (ccwLoop r₁ θ)) (deriv (fun t => W (ccwLoop r₁ t)) θ)
  set S₂ := ∫ ρ in r₁..1, liouville (W (ccwLoop ρ θ₂)) (deriv (fun s => W (ccwLoop s θ₂)) ρ)
  set S₁ := ∫ ρ in r₁..1, liouville (W (ccwLoop ρ θ₁)) (deriv (fun s => W (ccwLoop s θ₁)) ρ)
  have e1 := neg_abs_le I₁
  have e2 := neg_abs_le S₂
  have e3 := le_abs_self S₁
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hBM : 0 ≤ B * M := mul_nonneg hB0 hM0
  have hk1 : (n + 1) * B * (M * (2 * π * r₁)) * (θ₂ - θ₁) ≤
      (2 * n + 2) * B * M * (2 * π * (θ₂ - θ₁)) := by
    have : (n + 1) * B * (M * (2 * π * r₁)) * (θ₂ - θ₁) =
        ((n + 1) * (B * M)) * (2 * π * (θ₂ - θ₁)) * r₁ := by ring
    rw [this]
    have h0 : 0 ≤ ((n + 1) * (B * M)) * (2 * π * (θ₂ - θ₁)) := by
      have : 0 ≤ θ₂ - θ₁ := by linarith
      positivity
    nlinarith
  have hpos : 0 ≤ (n + 1) * B * M * (1 - r₁) :=
    mul_nonneg (by positivity) (by linarith)
  have key : -I₁ - S₂ + S₁ ≤ (2 * n + 2) * B * M * (2 * π * (θ₂ - θ₁) + 2 * (1 - r₁)) := by
    have : (2 * n + 2) * B * M * (2 * π * (θ₂ - θ₁) + 2 * (1 - r₁)) =
        (2 * n + 2) * B * M * (2 * π * (θ₂ - θ₁)) + 4 * ((n + 1) * B * M * (1 - r₁)) := by ring
    rw [this]
    linarith
  linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Set
open scoped ContDiff Real

theorem solution {n : ℕ} (W : ℂ → V n)
    (hW : ContDiffOn ℝ 2 W (closedBall 0 1)) (r₁ θ₁ θ₂ B M : ℝ) (hr₁ : 0 < r₁) (hr₁₁ : r₁ < 1)
    (hθ : θ₁ < θ₂) (hθ₁ : θ₂ ≤ θ₁ + 1)
    (hB : ∀ z ∈ (fun θ => ccwLoop r₁ θ) '' Icc θ₁ θ₂ ∪ (fun ρ => ccwLoop ρ θ₁) '' Icc r₁ 1 ∪
      (fun ρ => ccwLoop ρ θ₂) '' Icc r₁ 1, ‖W z‖ ≤ B)
    (hM : ∀ z ∈ (fun θ => ccwLoop r₁ θ) '' Icc θ₁ θ₂ ∪ (fun ρ => ccwLoop ρ θ₁) '' Icc r₁ 1 ∪
      (fun ρ => ccwLoop ρ θ₂) '' Icc r₁ 1, ‖fderivWithin ℝ W (closedBall 0 1) z‖ ≤ M) :
    IntegrableOn (fun z => omega0 (ds W z) (dt W z))
        ((fun p : ℝ × ℝ => ccwLoop p.1 p.2) '' (Ioo r₁ 1 ×ˢ Ioo θ₁ θ₂)) ∧
    ∫ z in (fun p : ℝ × ℝ => ccwLoop p.1 p.2) '' (Ioo r₁ 1 ×ˢ Ioo θ₁ θ₂),
        omega0 (ds W z) (dt W z) ≤
      (∫ θ in θ₁..θ₂, liouville (W (ccwLoop 1 θ)) (deriv (fun t => W (ccwLoop 1 t)) θ)) +
        (2 * n + 2) * B * M * (2 * π * (θ₂ - θ₁) + 2 * (1 - r₁)) :=
  integral_omega0_polarSector_le_aux W hW r₁ θ₁ θ₂ B M hr₁ hr₁₁ hθ hθ₁ hB hM
