-- Prove2me | solution 1 for FiniteEnergyPlane.exists_halfPlane_rescaling_of_boundary_scale
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T09:46:12.051581+00:00
-- url     : https://prove2.me/submissions/fc2e5a0f-dddb-4772-9803-3bebce56499e

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib
import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Theorems.hex_19.hex_a4.Thm_FiniteEnergyPlane_gradNorm_comp_of_differentiableAt
import Theorems.hex_68.hex_ac.Thm_FiniteEnergyPlane_energy_comp_of_injOn
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_29.hex_32.Thm_FiniteEnergyPlane_isJHolomorphicOn_comp_of_differentiableAt



/-! Plumbing for P fb9b3dbb: the Möbius map `m w = (i - w)/(i + w)` on the real line. -/

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped Real

theorem gbpm_exp_arctan (x : ℝ) :
    Complex.exp (((2 * Real.arctan x : ℝ) : ℂ) * Complex.I) * (1 - Complex.I * x) =
      1 + Complex.I * x := by
  set a := Real.arctan x with ha
  have hc : 0 < Real.cos a := Real.cos_arctan_pos x
  have hx : x = Real.sin a / Real.cos a := by rw [← Real.tan_eq_sin_div_cos, ha, Real.tan_arctan]
  have hs := Real.sin_sq_add_cos_sq a
  have hC : Real.cos (2 * a) + Real.sin (2 * a) * x = 1 := by
    rw [Real.cos_two_mul, Real.sin_two_mul, hx]; field_simp; nlinarith [hs]
  have hS : Real.sin (2 * a) - Real.cos (2 * a) * x = x := by
    rw [Real.cos_two_mul, Real.sin_two_mul, hx]; field_simp; nlinarith [hs]
  have he : Complex.exp (((2 * a : ℝ) : ℂ) * Complex.I) =
      (Real.cos (2 * a) : ℂ) + (Real.sin (2 * a) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [he]
  apply Complex.ext
  · simp [-Complex.ofReal_cos, -Complex.ofReal_sin]; linarith
  · simp [-Complex.ofReal_cos, -Complex.ofReal_sin]; linarith

theorem gbpm_m_real (x : ℝ) :
    (Complex.I - x) / (Complex.I + x) = ccwLoop 1 (Real.arctan x / π) := by
  have hden : Complex.I + x ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this
  have h1 : (1 : ℂ) - Complex.I * x ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this
  have e := gbpm_exp_arctan x
  have hl : ccwLoop 1 (Real.arctan x / π) =
      Complex.exp (((2 * Real.arctan x : ℝ) : ℂ) * Complex.I) := by
    simp only [ccwLoop, Complex.ofReal_one, one_mul]
    congr 2; push_cast; field_simp
  rw [hl, div_eq_iff hden]
  have e2 : Complex.exp (((2 * Real.arctan x : ℝ) : ℂ) * Complex.I) =
      (1 + Complex.I * x) / (1 - Complex.I * x) := by rw [eq_div_iff h1]; exact e
  rw [e2]; field_simp
  ring_nf; rw [Complex.I_sq]; ring

theorem gbpm_ccw_half (x : ℝ) :
    ccwLoop 1 (1 / 2 + Real.arctan x / π) = -((Complex.I - x) / (Complex.I + x)) := by
  rw [gbpm_m_real]
  simp only [ccwLoop, Complex.ofReal_one, one_mul]
  rw [show -Complex.exp (((2 * π * (Real.arctan x / π) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (π * Complex.I) * Complex.exp (((2 * π * (Real.arctan x / π) : ℝ) : ℂ) * Complex.I)
      by rw [Complex.exp_pi_mul_I]; ring, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem gbpm_n_ccw (x : ℝ) :
    Complex.I * (1 + ccwLoop 1 (1 / 2 + Real.arctan x / π)) /
      (1 - ccwLoop 1 (1 / 2 + Real.arctan x / π)) = x := by
  have hden : Complex.I + x ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this
  rw [gbpm_ccw_half]
  have h2 : (1 : ℂ) - -((Complex.I - x) / (Complex.I + x)) = 2 * Complex.I / (Complex.I + x) := by
    field_simp; ring
  rw [h2]
  field_simp
  ring

end FiniteEnergyPlane

/-! Child R of P fb9b3dbb: rescaling a disk at a boundary point to the upper half-plane. -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- `‖I + w‖² - ‖I - w‖² = 4 Im w`. -/
theorem gbpr_normSq_diff (w : ℂ) :
    ‖Complex.I + w‖ ^ 2 - ‖Complex.I - w‖ ^ 2 = 4 * w.im := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.I_re,
    Complex.I_im]
  ring

/-- `‖I + w‖² = ‖w‖² + 2 Im w + 1`. -/
theorem gbpr_one_le_norm_I_add (w : ℂ) (hw : 0 ≤ w.im) : 1 ≤ ‖Complex.I + w‖ := by
  have h : ‖Complex.I + w‖ ^ 2 = ‖w‖ ^ 2 + 2 * w.im + 1 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
    ring
  have h2 : 1 ≤ ‖Complex.I + w‖ ^ 2 := by rw [h]; nlinarith [sq_nonneg ‖w‖]
  by_contra hc
  push_neg at hc
  have := mul_lt_mul'' hc hc (norm_nonneg _) (norm_nonneg _)
  nlinarith

theorem exists_halfPlane_rescaling_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u (closedBall 0 1)) (hu₀ : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u)
    (ζ : ℂ) (hζ : ζ ∈ closedBall (0 : ℂ) 1) (R ε D : ℝ) (hD0 : 0 ≤ D) (hRD : 1 + D ≤ R)
    (hD : (1 - ‖ζ‖) * R ≤ D)
    (hloc : ∀ y ∈ ball (0 : ℂ) 1, ‖y - ζ‖ ≤ ε → gradNorm H u y ≤ 2 * R)
    (p : ℂ) (hp : p ∈ ball (0 : ℂ) 1) (hpζ : ‖p - ζ‖ * R ≤ 1) (hpR : R ≤ 2 * gradNorm H u p) :
    ∃ t : ℝ, ∃ v : ℂ → V 1, ContDiffOn ℝ ∞ v {z | 0 ≤ z.im} ∧ (∀ z : ℂ, 0 ≤ z.im → v z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im} v ∧
      energy H {z | 0 < z.im} v ≤ energy H (ball 0 1) u ∧
      (∀ x : ℝ, v x = u (ccwLoop 1 (t + Real.arctan (x / (2 * R)) / π))) ∧
      (∀ z : ℂ, 0 < z.im → ‖z‖ ≤ ε * R - D → gradNorm H v z ≤ 2) ∧
      ∃ w : ℂ, 0 < w.im ∧ ‖w‖ ≤ 2 * (1 + D) ∧ 1 ≤ 8 * gradNorm H v w := by
  classical
  obtain ⟨hAC, hprojs, haCs, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  have hR0 : 0 < R := by linarith
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
  have hζ1 : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.1 hζ
  -- `ζ ≠ 0`
  have hζn : 0 < ‖ζ‖ := by
    by_contra hc
    push_neg at hc
    have : ‖ζ‖ = 0 := le_antisymm hc (norm_nonneg _)
    rw [this] at hD; linarith
  have hζ0 : ζ ≠ 0 := norm_pos_iff.1 hζn
  set a : ℂ := ζ / (‖ζ‖ : ℂ) with ha
  have hζc : (‖ζ‖ : ℂ) ≠ 0 := by exact_mod_cast hζn.ne'
  have han : ‖a‖ = 1 := by
    rw [ha, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hζn.ne']
  have ha0 : a ≠ 0 := by rw [← norm_pos_iff, han]; norm_num
  have haζ : ‖a - ζ‖ = 1 - ‖ζ‖ := by
    have : a - ζ = ζ * ((1 - ‖ζ‖ : ℝ) / ‖ζ‖ : ℝ) := by
      rw [ha]; push_cast; field_simp
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith)
      (norm_nonneg _))]
    field_simp
  have haζR : ‖a - ζ‖ ≤ D / R := by
    rw [haζ, le_div_iff₀ hR0]; exact hD
  set t : ℝ := Complex.arg a / (2 * π) with ht
  have hta : ccwLoop 1 t = a := by
    have h := Complex.norm_mul_exp_arg_mul_I a
    rw [han, Complex.ofReal_one, one_mul] at h
    rw [← h]
    simp only [ccwLoop, Complex.ofReal_one, one_mul]
    congr 1; simp only [ht]; push_cast; field_simp
  -- the Möbius map
  set m : ℂ → ℂ := fun w => (Complex.I - w) / (Complex.I + w) with hm
  have hden : ∀ w : ℂ, 0 ≤ w.im → Complex.I + w ≠ 0 := fun w hw h => by
    have := congrArg Complex.im h
    simp at this; linarith
  have hnI : ∀ w : ℂ, 0 ≤ w.im → 0 < ‖Complex.I + w‖ := fun w hw => norm_pos_iff.2 (hden w hw)
  have hmn : ∀ w : ℂ, 0 ≤ w.im → ‖m w‖ = ‖Complex.I - w‖ / ‖Complex.I + w‖ := fun w _ => by
    simp only [hm, norm_div]
  have hmle : ∀ w : ℂ, 0 ≤ w.im → ‖m w‖ ≤ 1 := fun w hw => by
    rw [hmn w hw, div_le_one (hnI w hw)]
    have h := gbpr_normSq_diff w
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith)
  have hmlt : ∀ w : ℂ, 0 < w.im → ‖m w‖ < 1 := fun w hw => by
    rw [hmn w hw.le, div_lt_one (hnI w hw.le)]
    have h := gbpr_normSq_diff w
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith)
  have hmdiff : ∀ w : ℂ, 0 ≤ w.im → HasDerivAt m (-2 * Complex.I / (Complex.I + w) ^ 2) w := by
    intro w hw
    have h1 : HasDerivAt (fun x : ℂ => Complex.I - x) (-1) w := by
      exact ((hasDerivAt_const w Complex.I).sub (hasDerivAt_id' w)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℂ => Complex.I + x) 1 w := by
      exact ((hasDerivAt_const w Complex.I).add (hasDerivAt_id' w)).congr_deriv (by ring)
    exact (h1.div h2 (hden w hw)).congr_deriv (by field_simp [hden w hw]; ring)
  have hm1 : ∀ w : ℂ, 0 ≤ w.im → m w - 1 = -2 * w / (Complex.I + w) := fun w hw => by
    simp only [hm]; field_simp [hden w hw]; ring
  -- the rescaled map
  set s : ℂ → ℂ := fun z => z / (2 * R) with hs
  have hsim : ∀ z : ℂ, (s z).im = z.im / (2 * R) := fun z => by
    simp only [hs]
    rw [show (2 * (R : ℂ)) = ((2 * R : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im]
  have hsim0 : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ (s z).im := fun z hz => by
    rw [hsim]; positivity
  have hsim1 : ∀ z : ℂ, 0 < z.im → 0 < (s z).im := fun z hz => by
    rw [hsim]; positivity
  have hsn : ∀ z : ℂ, ‖s z‖ = ‖z‖ / (2 * R) := fun z => by
    simp only [hs, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    norm_num
  set g : ℂ → ℂ := fun z => a * m (s z) with hg
  have hgd : ∀ z : ℂ, 0 ≤ z.im →
      HasDerivAt g (a * (-2 * Complex.I / (Complex.I + s z) ^ 2 * (1 / (2 * R)))) z := by
    intro z hz
    have hs' : HasDerivAt s (1 / (2 * R)) z := (hasDerivAt_id' z).div_const _
    exact ((hmdiff (s z) (hsim0 z hz)).comp z hs').const_mul a
  have hgnorm : ∀ z : ℂ, 0 ≤ z.im → ‖g z‖ = ‖m (s z)‖ := fun z _ => by
    simp only [hg, norm_mul, han, one_mul]
  have hgD : ∀ z : ℂ, 0 ≤ z.im → g z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 (by rw [hgnorm z hz]; exact hmle _ (hsim0 z hz))
  have hgB : ∀ z : ℂ, 0 < z.im → g z ∈ ball (0 : ℂ) 1 := fun z hz =>
    mem_ball_zero_iff.2 (by rw [hgnorm z hz.le]; exact hmlt _ (hsim1 z hz))
  have hdg : ∀ z : ℂ, 0 ≤ z.im → ‖deriv g z‖ = 1 / (R * ‖Complex.I + s z‖ ^ 2) := by
    intro z hz
    rw [(hgd z hz).deriv]
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    have hRn : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hR0.le]
    simp only [norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_I, han, one_mul, norm_one,
      h2, hRn]
    have := hnI _ (hsim0 z hz)
    field_simp
  -- the transferred map
  set v : ℂ → V 1 := fun z => u (g z) with hv
  set Hc : Set ℂ := {z : ℂ | 0 ≤ z.im} with hHc
  set Hp : Set ℂ := {z : ℂ | 0 < z.im} with hHp
  have hHpo : IsOpen Hp := isOpen_lt continuous_const Complex.continuous_im
  have hgcd : ContDiffOn ℝ ∞ g Hc := by
    have h : ContDiffOn ℂ ∞ g Hc := by
      refine contDiffOn_const.mul ?_
      have hsc : ContDiffOn ℂ ∞ s Hc := (contDiffOn_id.div_const _)
      exact ((contDiffOn_const.sub hsc).div (contDiffOn_const.add hsc)) fun w hw =>
        hden _ (hsim0 w hw)
    exact h.restrict_scalars ℝ
  have hvs : ContDiffOn ℝ ∞ v Hc := hu.comp hgcd fun z hz => hgD z hz
  have hv0 : ∀ z : ℂ, 0 ≤ z.im → v z ≠ 0 := fun z hz => hu₀ _ (hgD z hz)
  have hvhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) Hp v :=
    isJHolomorphicOn_comp_of_differentiableAt (Jtilde H J) (ball 0 1) Hp u hhol
      (fun z hz => hAC.2.2 (u z) (hu₀ z (ball_subset_closedBall hz))) g
      (fun z hz => ⟨(hgd z (le_of_lt hz)).differentiableAt, hgB z hz⟩)
  have hdA : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ (fun y => aCoord H (u y)) z := by
    intro z hz
    have h := (haCs.comp hu fun y hy => hu₀ y hy).differentiableOn (by simp)
    exact (h z (ball_subset_closedBall hz)).differentiableAt
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
  have hdP : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ (fun y => proj H (u y)) z := by
    intro z hz
    have h := (hprojs.comp hu fun y hy => hu₀ y hy).differentiableOn (by simp)
    exact (h z (ball_subset_closedBall hz)).differentiableAt
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
  -- injectivity of `g`
  have hginj : Set.InjOn g Hp := by
    intro w₁ hw₁ w₂ hw₂ h
    have h1 := hden _ (hsim0 w₁ (le_of_lt hw₁))
    have h2 := hden _ (hsim0 w₂ (le_of_lt hw₂))
    simp only [hg, hm] at h
    have h' := mul_left_cancel₀ ha0 h
    rw [div_eq_div_iff h1 h2] at h'
    have : (2 * Complex.I) * (s w₂ - s w₁) = 0 := by linear_combination h'
    rcases mul_eq_zero.1 this with h3 | h3
    · simp at h3
    · have h4 : s w₁ = s w₂ := (sub_eq_zero.1 h3).symm
      simp only [hs] at h4
      have h5 : (2 * (R : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hRc
      exact (div_left_inj' h5).1 h4
  have hvE : energy H Hp v ≤ energy H (ball 0 1) u := by
    have h := (energy_comp_of_injOn H u g Hp hHpo.measurableSet
      (fun w hw => (hgd w (le_of_lt hw)).differentiableAt) hginj
      (fun w hw => hdA _ (hgB w hw)) (fun w hw => hdP _ (hgB w hw))).1
    rw [h]
    refine iSup₂_mono fun _ _ => lintegral_mono_set ?_
    rintro _ ⟨w, hw, rfl⟩
    exact hgB w hw
  -- boundary values
  have hvb : ∀ x : ℝ, v x = u (ccwLoop 1 (t + Real.arctan (x / (2 * R)) / π)) := by
    intro x
    simp only [hv]
    congr 1
    simp only [hg, hm, hs]
    rw [show (x : ℂ) / (2 * R) = ((x / (2 * R) : ℝ) : ℂ) by push_cast; ring, gbpm_m_real, ← hta]
    simp only [ccwLoop, Complex.ofReal_one, one_mul]
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  -- the gradient bound
  have hgrad : ∀ z : ℂ, 0 < z.im → ‖z‖ ≤ ε * R - D → gradNorm H v z ≤ 2 := by
    intro z hz hzr
    have hgz := gradNorm_comp_of_differentiableAt H u g z (hgd z hz.le).differentiableAt
      (hdA _ (hgB z hz)) (hdP _ (hgB z hz))
    have hclose : ‖g z - ζ‖ ≤ ε := by
      have e1 : g z - ζ = a * (m (s z) - 1) + (a - ζ) := by simp only [hg]; ring
      have hm1' := hm1 (s z) (hsim0 z hz.le)
      have hb1 : ‖m (s z) - 1‖ ≤ ‖z‖ / R := by
        rw [hm1', norm_div, norm_mul, norm_neg]
        have h2 : ‖(2 : ℂ)‖ = 2 := by simp
        rw [h2, hsn]
        have hI := gbpr_one_le_norm_I_add (s z) (hsim0 z hz.le)
        rw [div_le_iff₀ (by linarith)]
        have : 2 * (‖z‖ / (2 * R)) = ‖z‖ / R := by field_simp
        rw [this]
        exact le_mul_of_one_le_right (div_nonneg (norm_nonneg _) hR0.le) hI
      calc ‖g z - ζ‖ ≤ ‖a * (m (s z) - 1)‖ + ‖a - ζ‖ := by rw [e1]; exact norm_add_le _ _
        _ ≤ ‖z‖ / R + D / R := by rw [norm_mul, han, one_mul]; exact add_le_add hb1 haζR
        _ = (‖z‖ + D) / R := by ring
        _ ≤ ε := by rw [div_le_iff₀ hR0]; linarith
    have hub := hloc _ (hgB z hz) hclose
    rw [hgz, hdg z hz.le]
    have hI := gbpr_one_le_norm_I_add (s z) (hsim0 z hz.le)
    have hI2 : 1 ≤ ‖Complex.I + s z‖ ^ 2 := one_le_pow₀ hI
    have hgn : 0 ≤ gradNorm H u (g z) := add_nonneg (norm_nonneg _) (norm_nonneg _)
    calc 1 / (R * ‖Complex.I + s z‖ ^ 2) * gradNorm H u (g z)
        ≤ 1 / R * (2 * R) := by
          apply mul_le_mul _ hub hgn (by positivity)
          apply one_div_le_one_div_of_le hR0
          nlinarith
      _ = 2 := by field_simp
  -- the point of large gradient
  set q : ℂ := p / a with hq
  have hqa : a * q = p := by rw [hq]; field_simp
  have hq1 : ‖q - 1‖ ≤ (1 + D) / R := by
    have : q - 1 = (p - a) / a := by rw [hq]; field_simp
    rw [this, norm_div, han, div_one]
    calc ‖p - a‖ ≤ ‖p - ζ‖ + ‖a - ζ‖ := by
          rw [show p - a = (p - ζ) - (a - ζ) by ring]; exact norm_sub_le _ _
      _ ≤ 1 / R + D / R := by
          refine add_le_add ?_ haζR
          rw [le_div_iff₀ hR0]; exact hpζ
      _ = (1 + D) / R := by ring
  have hDR : (1 + D) / R ≤ 1 := by rw [div_le_one hR0]; exact hRD
  have hq1' : 1 ≤ ‖1 + q‖ := by
    have h := norm_sub_norm_le (2 : ℂ) (1 - q)
    rw [show (2 : ℂ) - (1 - q) = 1 + q by ring, norm_sub_rev] at h
    have : ‖(2 : ℂ)‖ = 2 := by simp
    linarith
  have h1q : (1 : ℂ) + q ≠ 0 := by
    intro h; rw [h, norm_zero] at hq1'; linarith
  set w₁ : ℂ := Complex.I * (1 - q) / (1 + q) with hw₁
  have hIw : Complex.I + w₁ = 2 * Complex.I / (1 + q) := by rw [hw₁]; field_simp; ring
  have hIw0 : Complex.I + w₁ ≠ 0 := by rw [hIw]; exact div_ne_zero (by simp) h1q
  have hmw : m w₁ = q := by
    simp only [hm]
    rw [div_eq_iff hIw0, hIw, hw₁]
    field_simp
    ring
  have hqn : ‖q‖ < 1 := by
    rw [hq, norm_div, han, div_one]; exact mem_ball_zero_iff.1 hp
  have hw₁im : 0 < w₁.im := by
    have h := gbpr_normSq_diff w₁
    by_contra hc
    push_neg at hc
    have hle : ‖Complex.I + w₁‖ ≤ ‖Complex.I - w₁‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith)
    have hIw0' : 0 < ‖Complex.I + w₁‖ := norm_pos_iff.2 hIw0
    have : ‖m w₁‖ ≥ 1 := by
      simp only [hm, norm_div]; rw [ge_iff_le, le_div_iff₀ hIw0', one_mul]; exact hle
    rw [hmw] at this; linarith
  have hw₁n : ‖w₁‖ ≤ (1 + D) / R := by
    rw [hw₁, norm_div, norm_mul, Complex.norm_I, one_mul, norm_sub_rev]
    exact (div_le_self (norm_nonneg _) hq1').trans hq1
  set w : ℂ := 2 * R * w₁ with hwdef
  have hsw : s w = w₁ := by simp only [hs, hwdef]; field_simp
  have hwim : 0 < w.im := by
    have : w.im = 2 * R * w₁.im := by simp [hwdef, Complex.mul_im]
    rw [this]; positivity
  have hgw : g w = p := by simp only [hg]; rw [hsw, hmw, hqa]
  refine ⟨t, v, hvs, hv0, hvhol, hvE, hvb, hgrad, w, hwim, ?_, ?_⟩
  · have : ‖w‖ = 2 * R * ‖w₁‖ := by
      simp only [hwdef, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le]
      norm_num
    rw [this]
    calc 2 * R * ‖w₁‖ ≤ 2 * R * ((1 + D) / R) := by gcongr
      _ = 2 * (1 + D) := by field_simp
  · have hgz := gradNorm_comp_of_differentiableAt H u g w (hgd w hwim.le).differentiableAt
      (hdA _ (hgB w hwim)) (hdP _ (hgB w hwim))
    rw [hgz, hdg w hwim.le, hgw, hsw]
    have hI2 : ‖Complex.I + w₁‖ ≤ 2 := by
      have := norm_add_le Complex.I w₁
      rw [Complex.norm_I] at this
      linarith
    have hIp : 0 < ‖Complex.I + w₁‖ := norm_pos_iff.2 hIw0
    have hsq : ‖Complex.I + w₁‖ ^ 2 ≤ 4 := by nlinarith
    have hgp : 0 ≤ gradNorm H u p := add_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [show 8 * (1 / (R * ‖Complex.I + w₁‖ ^ 2) * gradNorm H u p) =
      8 * gradNorm H u p / (R * ‖Complex.I + w₁‖ ^ 2) by ring]
    rw [le_div_iff₀ (by positivity)]
    nlinarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u (closedBall 0 1)) (hu₀ : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u)
    (ζ : ℂ) (hζ : ζ ∈ closedBall (0 : ℂ) 1) (R ε D : ℝ) (hD0 : 0 ≤ D) (hRD : 1 + D ≤ R)
    (hD : (1 - ‖ζ‖) * R ≤ D)
    (hloc : ∀ y ∈ ball (0 : ℂ) 1, ‖y - ζ‖ ≤ ε → gradNorm H u y ≤ 2 * R)
    (p : ℂ) (hp : p ∈ ball (0 : ℂ) 1) (hpζ : ‖p - ζ‖ * R ≤ 1) (hpR : R ≤ 2 * gradNorm H u p) :
    ∃ t : ℝ, ∃ v : ℂ → V 1, ContDiffOn ℝ ∞ v {z | 0 ≤ z.im} ∧ (∀ z : ℂ, 0 ≤ z.im → v z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im} v ∧
      energy H {z | 0 < z.im} v ≤ energy H (ball 0 1) u ∧
      (∀ x : ℝ, v x = u (ccwLoop 1 (t + Real.arctan (x / (2 * R)) / π))) ∧
      (∀ z : ℂ, 0 < z.im → ‖z‖ ≤ ε * R - D → gradNorm H v z ≤ 2) ∧
      ∃ w : ℂ, 0 < w.im ∧ ‖w‖ ≤ 2 * (1 + D) ∧ 1 ≤ 8 * gradNorm H v w :=
  exists_halfPlane_rescaling_aux H hH J hJ u hu hu₀ hhol ζ hζ R ε D hD0 hRD hD hloc p hp hpζ hpR
