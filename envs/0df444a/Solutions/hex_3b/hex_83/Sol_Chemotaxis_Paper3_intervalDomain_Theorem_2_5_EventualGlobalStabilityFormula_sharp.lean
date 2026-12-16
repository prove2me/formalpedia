-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomain_Theorem_2_5_EventualGlobalStabilityFormula_sharp
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T05:58:43.369219+00:00
-- url     : https://prove2.me/submissions/3140ddce-aca2-4ed0-bab4-85c7d17ac6c7

import Definitions.hex_d1.hex_6d.Def_Chemotaxis_Paper2_IntervalDomainL2UDifferenceEnergy
import Definitions.hex_cd.hex_99.Def_Chemotaxis_Paper2_IntervalDomainLpTimeLeibniz
import Definitions.hex_3a.hex_35.Def_Chemotaxis_Paper3_IntervalDomainEntropyBasinEntry
import Definitions.hex_91.hex_a1.Def_Chemotaxis_Paper3_IntervalDomainGlobalTailLipschitz
import Definitions.hex_a6.hex_49.Def_Chemotaxis_Paper3_IntervalDomainNegativeSensitivityMassConvergence
import Definitions.hex_06.hex_a4.Def_Chemotaxis_Paper3_MinimalFormulaEigenvalue
import Mathlib
import Theorems.hex_18.hex_22.Thm_Chemotaxis_Paper2_IntervalDomainRestartedLpLinfConstruction_solutionSlice_le_of_restart_affine_lp
import Theorems.hex_66.hex_55.Thm_Chemotaxis_Paper2_TimeShift_regularityTimeShiftWorks
import Theorems.hex_03.hex_33.Thm_Chemotaxis_Paper3_exists_minimal_critical_lp_damping_constant
import Theorems.hex_a2.hex_d1.Thm_Chemotaxis_Paper3_exists_uniform_critical_bootstrap_damping
import Theorems.hex_84.hex_97.Thm_Chemotaxis_Paper3_intervalDomain_entropyDiffusionChemotaxis_half_young
import Theorems.hex_92.hex_06.Thm_Chemotaxis_Paper3_intervalDomain_entropyTimeTerm_eq_lp_one_sub_zero
import Theorems.hex_2a.hex_e9.Thm_Chemotaxis_Paper3_intervalDomain_entropy_hasDerivAt
import Theorems.hex_82.hex_de.Thm_Chemotaxis_Paper3_intervalDomain_minimal2_signal_energy_exponential_decay
import Theorems.hex_fa.hex_8e.Thm_Chemotaxis_Paper3_intervalDomain_minimal_eventualC1_of_supCloseSlice_of_massGap
import Theorems.hex_57.hex_48.Thm_Chemotaxis_Paper3_intervalDomain_minimal_signal_elliptic_l2
import Theorems.hex_47.hex_99.Thm_Chemotaxis_Paper3_intervalDomain_minimal_signal_pairing_slope_eq_twice
import Theorems.hex_3d.hex_16.Thm_Chemotaxis_Paper3_intervalDomain_solution_signal_lower_of_mass_upper
import Theorems.hex_34.hex_55.Thm_Chemotaxis_Paper3_intervalDomain_thetaDissipation_uniform_small_of_integral_small
import Theorems.hex_df.hex_10.Thm_Chemotaxis_Paper3_interval_entropyElliptic_gradient_estimate

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set
open scoped Interval Real
noncomputable section
namespace Chemotaxis.Poincare
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The even reflection `x ↦ φ |x|` of a function integrable on `[0, 1]` is
integrable on `[-1, 1]`. -/
theorem intervalIntegrable_comp_abs_neg_one_one {φ : ℝ → ℝ}
    (hφ : IntervalIntegrable φ volume 0 1) :
    IntervalIntegrable (fun x => φ |x|) volume (-1) 1 := by
  have hneg : IntervalIntegrable (fun x => φ (-x)) volume (-1) 0 := by
    have h := (IntervalIntegrable.iff_comp_neg (f := φ) (a := 0) (b := 1)).mp hφ
    simpa using h.symm
  have hleft : IntervalIntegrable (fun x => φ |x|) volume (-1) 0 := by
    refine hneg.congr (fun x hx => ?_)
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
    simp only [abs_of_nonpos hx.2]
  have hright : IntervalIntegrable (fun x => φ |x|) volume 0 1 := by
    refine hφ.congr (fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    simp only [abs_of_pos hx.1]
  exact hleft.trans hright
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The integral of the even reflection over `[-1, 1]` is twice the integral
over `[0, 1]`. -/
theorem integral_comp_abs_neg_one_one {φ : ℝ → ℝ}
    (hφ : IntervalIntegrable φ volume 0 1) :
    ∫ x in (-1 : ℝ)..1, φ |x| = 2 * ∫ x in (0 : ℝ)..1, φ x := by
  have hfull := intervalIntegrable_comp_abs_neg_one_one hφ
  have hleft : IntervalIntegrable (fun x => φ |x|) volume (-1) 0 :=
    hfull.mono_set (by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0), uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Icc_subset_Icc le_rfl zero_le_one)
  have hright : IntervalIntegrable (fun x => φ |x|) volume 0 1 :=
    hfull.mono_set (by
      rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Icc_subset_Icc (by norm_num) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright]
  have h1 : ∫ x in (-1 : ℝ)..0, φ |x| = ∫ x in (0 : ℝ)..1, φ x := by
    have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 0) φ
    have hcongr : ∫ x in (-1 : ℝ)..0, φ |x| = ∫ x in (-1 : ℝ)..0, φ (-x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
      simp only [abs_of_nonpos hx.2]
    rw [hcongr, h]
    simp
  have h2 : ∫ x in (0 : ℝ)..1, φ |x| = ∫ x in (0 : ℝ)..1, φ x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    simp only [abs_of_nonneg hx.1]
  rw [h1, h2]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The odd reflection of a function integrable on `[0, 1]`, viewed as a complex
function, is integrable on `[-1, 1]`. -/
theorem intervalIntegrable_oddReflection {ψ : ℝ → ℝ}
    (hψ : IntervalIntegrable ψ volume 0 1) :
    IntervalIntegrable
      (fun x : ℝ => if x < 0 then -((ψ (-x) : ℝ) : ℂ) else ((ψ x : ℝ) : ℂ))
      volume (-1) 1 := by
  have hneg : IntervalIntegrable (fun x => ψ (-x)) volume (-1) 0 := by
    have h := (IntervalIntegrable.iff_comp_neg (f := ψ) (a := 0) (b := 1)).mp hψ
    simpa using h.symm
  have hnegC : IntervalIntegrable (fun x => ((ψ (-x) : ℝ) : ℂ)) volume (-1) 0 :=
    ⟨Integrable.ofReal hneg.1, Integrable.ofReal hneg.2⟩
  have hposC : IntervalIntegrable (fun x => ((ψ x : ℝ) : ℂ)) volume 0 1 :=
    ⟨Integrable.ofReal hψ.1, Integrable.ofReal hψ.2⟩
  have hleft : IntervalIntegrable
      (fun x : ℝ => if x < 0 then -((ψ (-x) : ℝ) : ℂ) else ((ψ x : ℝ) : ℂ))
      volume (-1) 0 := by
    refine hnegC.neg.congr_uIoo (fun x hx => ?_)
    rw [uIoo_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
    simp [hx.2]
  have hright : IntervalIntegrable
      (fun x : ℝ => if x < 0 then -((ψ (-x) : ℝ) : ℂ) else ((ψ x : ℝ) : ℂ))
      volume 0 1 := by
    refine hposC.congr_uIoo (fun x hx => ?_)
    rw [uIoo_of_le zero_le_one] at hx
    simp [not_lt.mpr hx.1.le]
  exact hleft.trans hright
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The squared modulus of the odd reflection is the even reflection of the
square. -/
theorem norm_sq_oddReflection (ψ : ℝ → ℝ) (x : ℝ) :
    ‖(if x < 0 then -((ψ (-x) : ℝ) : ℂ) else ((ψ x : ℝ) : ℂ))‖ ^ 2 =
      ψ |x| ^ 2 := by
  by_cases hx : x < 0
  · rw [if_pos hx, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs, abs_of_neg hx]
  · rw [if_neg hx, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      abs_of_nonneg (not_lt.mp hx)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A complex function on `[-1, 1]` that is integrable and has integrable
squared modulus lies in `L²` of `(-1, 1]`. -/
theorem memLp_two_Ioc_neg_one_one {F : ℝ → ℂ}
    (hF : IntervalIntegrable F volume (-1) 1)
    (hF2 : IntervalIntegrable (fun x => ‖F x‖ ^ 2) volume (-1) 1) :
    MemLp F 2 (volume.restrict (Ioc (-1) 1)) := by
  have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by norm_num : (-1 : ℝ) ≤ 1)).mp hF
  have h2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by norm_num : (-1 : ℝ) ≤ 1)).mp hF2
  exact (memLp_two_iff_integrable_sq_norm (Integrable.aestronglyMeasurable h1)).mpr h2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The zeroth Fourier coefficient of the even reflection is the mean of `g`
over `[0, 1]`; it vanishes for mean-zero `g`. -/
theorem fourierCoeffOn_evenReflection_zero (hab : (-1 : ℝ) < 1) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1)
    (hmean : ∫ x in (0 : ℝ)..1, g x = 0) :
    fourierCoeffOn hab (fun x : ℝ => ((g |x| : ℝ) : ℂ)) 0 = 0 := by
  rw [fourierCoeffOn_eq_integral]
  simp only [neg_zero, fourier_zero, one_smul]
  rw [intervalIntegral.integral_ofReal]
  have h : ∫ x in (-1 : ℝ)..1, g |x| = 2 * ∫ x in (0 : ℝ)..1, g x :=
    integral_comp_abs_neg_one_one hg
  rw [h, hmean]
  simp
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- For a nonzero frequency the Fourier coefficient of the odd reflection of
`g'` is `π i n` times the Fourier coefficient of the even reflection of `g`, so
its squared modulus is at least `π²` times that of the even reflection. -/
theorem pi_sq_mul_norm_sq_fourierCoeffOn_evenReflection_le
    (hab : (-1 : ℝ) < 1) {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 1))
    (hg_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' x) x)
    (hH : IntervalIntegrable
      (fun x : ℝ => if x < 0 then -((g' (-x) : ℝ) : ℂ) else ((g' x : ℝ) : ℂ))
      volume (-1) 1)
    {n : ℤ} (hn : n ≠ 0) :
    Real.pi ^ 2 * ‖fourierCoeffOn hab (fun x : ℝ => ((g |x| : ℝ) : ℂ)) n‖ ^ 2 ≤
      ‖fourierCoeffOn hab
        (fun x : ℝ => if x < 0 then -((g' (-x) : ℝ) : ℂ) else ((g' x : ℝ) : ℂ)) n‖ ^ 2 := by
  have hG_cont : ContinuousOn (fun x : ℝ => ((g |x| : ℝ) : ℂ)) [[(-1 : ℝ), 1]] := by
    rw [uIcc_of_le hab.le]
    exact Complex.continuous_ofReal.comp_continuousOn
      (hg_cont.comp continuous_abs.continuousOn
        (fun x hx => ⟨abs_nonneg x, abs_le.mpr hx⟩))
  have hderiv : ∀ x ∈ Ioo (min (-1 : ℝ) 1) (max (-1) 1),
      HasDerivWithinAt (fun x : ℝ => ((g |x| : ℝ) : ℂ))
        (if x < 0 then -((g' (-x) : ℝ) : ℂ) else ((g' x : ℝ) : ℂ)) (Ioi x) x := by
    intro x hx
    have hmin : min (-1 : ℝ) 1 = -1 := by norm_num
    have hmax : max (-1 : ℝ) 1 = 1 := by norm_num
    rw [hmin, hmax] at hx
    rcases lt_or_ge x 0 with hneg | hnn
    · have hd0 : HasDerivAt (fun y => g (-y)) (-g' (-x)) x := by
        have h := (hg_deriv (-x) ⟨by linarith, by linarith [hx.1]⟩).comp x
          (hasDerivAt_neg x)
        simpa [Function.comp_def] using h
      have hev : (fun y : ℝ => ((g |y| : ℝ) : ℂ)) =ᶠ[nhds x]
          (fun y : ℝ => ((g (-y) : ℝ) : ℂ)) := by
        filter_upwards [Iio_mem_nhds hneg] with y hy
        simp only [abs_of_neg (Set.mem_Iio.mp hy)]
      have hd := hd0.ofReal_comp.congr_of_eventuallyEq hev
      rw [if_pos hneg, ← Complex.ofReal_neg]
      exact hd.hasDerivWithinAt
    · have hd := ((hg_deriv x ⟨hnn, hx.2.le⟩).ofReal_comp).hasDerivWithinAt (s := Ioi x)
      have hd' : HasDerivWithinAt (fun y : ℝ => ((g |y| : ℝ) : ℂ)) ((g' x : ℝ) : ℂ)
          (Ioi x) x :=
        hd.congr (fun y hy => by
            simp only [abs_of_nonneg (hnn.trans (le_of_lt (Set.mem_Ioi.mp hy)))])
          (by simp only [abs_of_nonneg hnn])
      rw [if_neg (not_lt.mpr hnn)]
      exact hd'
  have hcoef := fourierCoeffOn_of_hasDeriv_right hab hn hG_cont hderiv hH
  simp only [abs_neg, abs_one, sub_self, mul_zero, zero_sub] at hcoef
  set A := fourierCoeffOn hab (fun x : ℝ => ((g |x| : ℝ) : ℂ)) n with hA
  set B := fourierCoeffOn hab
    (fun x : ℝ => if x < 0 then -((g' (-x) : ℝ) : ℂ) else ((g' x : ℝ) : ℂ)) n with hB
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hrel : B = (Real.pi * Complex.I * n) * A := by
    rw [hcoef]
    push_cast
    field_simp
    ring
  have hnorm : ‖B‖ = Real.pi * |(n : ℝ)| * ‖A‖ := by
    rw [hrel, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I,
      Complex.norm_intCast, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hn
  have hn2 : (1 : ℝ) ≤ |(n : ℝ)| ^ 2 := by nlinarith
  rw [hnorm]
  calc Real.pi ^ 2 * ‖A‖ ^ 2 = (Real.pi * ‖A‖) ^ 2 * 1 := by ring
    _ ≤ (Real.pi * ‖A‖) ^ 2 * |(n : ℝ)| ^ 2 :=
        mul_le_mul_of_nonneg_left hn2 (sq_nonneg _)
    _ = (Real.pi * |(n : ℝ)| * ‖A‖) ^ 2 := by ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Sharp Poincaré inequality for mean-zero functions on `[0, 1]`:
`π² ∫₀¹ g² ≤ ∫₀¹ g'²`. -/
theorem poincare_unit_interval_sharp_of_mean_zero {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc (0 : ℝ) 1))
    (hg_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' x) x)
    (hg'_int : IntervalIntegrable g' volume 0 1)
    (hg'_sq_int : IntervalIntegrable (fun x => g' x ^ 2) volume 0 1)
    (hmean : ∫ x in (0 : ℝ)..1, g x = 0) :
    Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, g x ^ 2 ≤ ∫ x in (0 : ℝ)..1, g' x ^ 2 := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hg_int : IntervalIntegrable g volume 0 1 :=
    hg_cont.intervalIntegrable_of_Icc zero_le_one
  have hg_sq_int : IntervalIntegrable (fun x => g x ^ 2) volume 0 1 :=
    (hg_cont.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hG_cont : ContinuousOn (fun x : ℝ => ((g |x| : ℝ) : ℂ)) (Icc (-1) 1) :=
    Complex.continuous_ofReal.comp_continuousOn
      (hg_cont.comp continuous_abs.continuousOn
        (fun x hx => ⟨abs_nonneg x, abs_le.mpr hx⟩))
  have hG_int : IntervalIntegrable (fun x : ℝ => ((g |x| : ℝ) : ℂ)) volume (-1) 1 :=
    hG_cont.intervalIntegrable_of_Icc hab.le
  have hGnorm : ∀ x : ℝ, ‖((g |x| : ℝ) : ℂ)‖ ^ 2 = g |x| ^ 2 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hG_sq : IntervalIntegrable (fun x : ℝ => ‖((g |x| : ℝ) : ℂ)‖ ^ 2) volume (-1) 1 := by
    simp only [hGnorm]
    exact intervalIntegrable_comp_abs_neg_one_one (φ := fun x => g x ^ 2) hg_sq_int
  have hH_int := intervalIntegrable_oddReflection hg'_int
  have hH_sq : IntervalIntegrable
      (fun x : ℝ =>
        ‖(if x < 0 then -((g' (-x) : ℝ) : ℂ) else ((g' x : ℝ) : ℂ))‖ ^ 2)
      volume (-1) 1 := by
    simp only [norm_sq_oddReflection]
    exact intervalIntegrable_comp_abs_neg_one_one (φ := fun x => g' x ^ 2) hg'_sq_int
  have hsG := hasSum_sq_fourierCoeffOn hab (memLp_two_Ioc_neg_one_one hG_int hG_sq)
  have hsH := hasSum_sq_fourierCoeffOn hab (memLp_two_Ioc_neg_one_one hH_int hH_sq)
  have hle : ∀ n : ℤ,
      Real.pi ^ 2 * ‖fourierCoeffOn hab (fun x : ℝ => ((g |x| : ℝ) : ℂ)) n‖ ^ 2 ≤
        ‖fourierCoeffOn hab
          (fun x : ℝ => if x < 0 then -((g' (-x) : ℝ) : ℂ) else ((g' x : ℝ) : ℂ)) n‖ ^ 2 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [fourierCoeffOn_evenReflection_zero hab hg_int hmean, norm_zero]
      have h0 := sq_nonneg ‖fourierCoeffOn hab
        (fun x : ℝ => if x < 0 then -((g' (-x) : ℝ) : ℂ) else ((g' x : ℝ) : ℂ)) 0‖
      nlinarith
    · exact pi_sq_mul_norm_sq_fourierCoeffOn_evenReflection_le hab hg_cont hg_deriv
        hH_int hn
  have key := hasSum_le hle (hsG.mul_left (Real.pi ^ 2)) hsH
  have eG : ∫ x in (-1 : ℝ)..1, ‖((g |x| : ℝ) : ℂ)‖ ^ 2 =
      2 * ∫ x in (0 : ℝ)..1, g x ^ 2 := by
    simp only [hGnorm]
    exact integral_comp_abs_neg_one_one (φ := fun x => g x ^ 2) hg_sq_int
  have eH : ∫ x in (-1 : ℝ)..1,
      ‖(if x < 0 then -((g' (-x) : ℝ) : ℂ) else ((g' x : ℝ) : ℂ))‖ ^ 2 =
        2 * ∫ x in (0 : ℝ)..1, g' x ^ 2 := by
    simp only [norm_sq_oddReflection]
    exact integral_comp_abs_neg_one_one (φ := fun x => g' x ^ 2) hg'_sq_int
  rw [eG, eH, smul_eq_mul, smul_eq_mul] at key
  have h2 : ((1 : ℝ) - -1)⁻¹ = 1 / 2 := by norm_num
  rw [h2] at key
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Sharp Neumann–Poincaré inequality on `[0, 1]`.**  For `f` continuously
differentiable in the sense of the hypotheses, with mean `f̄ = ∫₀¹ f`,
`π² ∫₀¹ (f - f̄)² ≤ ∫₀¹ f'²`.  The hypotheses are those of
`poincare_unit_interval_coarse`; the constant `π²` is the first nonzero Neumann
eigenvalue and cannot be improved. -/
theorem poincare_unit_interval_sharp
    {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (0 : ℝ) 1))
    (hf_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hf'_int : IntervalIntegrable f' volume 0 1)
    (hf'_sq_int : IntervalIntegrable (fun x => f' x ^ 2) volume 0 1) :
    let fbar := ∫ x in (0 : ℝ)..1, f x
    Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, (f x - fbar) ^ 2 ≤
      ∫ x in (0 : ℝ)..1, f' x ^ 2 := by
  intro fbar
  refine poincare_unit_interval_sharp_of_mean_zero (g := fun x => f x - fbar)
    (hf_cont.sub continuousOn_const) ?_ hf'_int hf'_sq_int ?_
  · intro x hx
    have h := (hf_deriv x hx).sub (hasDerivAt_const x fbar)
    simp only [sub_zero] at h
    exact h
  · show ∫ x in (0 : ℝ)..1, (f x - fbar) = 0
    rw [intervalIntegral.integral_sub (hf_cont.intervalIntegrable_of_Icc zero_le_one)
      intervalIntegrable_const, intervalIntegral.integral_const]
    simp only [sub_zero, one_smul, fbar, sub_self]
end Chemotaxis.Poincare
end
end

section
open Filter Set Topology
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A positive-time differential inequality `E' / p + E ≤ K` forces the
trajectory into the fixed absorbing interval `(-∞, K + 1]`.  No initial
energy occurs in the eventual bound; it only affects the entrance time. -/
theorem eventually_le_add_one_of_linear_damping
    {E : ℝ → ℝ} {p K : ℝ}
    (hp : 0 < p)
    (hderiv : ∀ t, 0 < t → HasDerivAt E (deriv E t) t)
    (hdamp : ∀ t, 0 < t → (1 / p) * deriv E t + E t ≤ K) :
    ∀ᶠ t : ℝ in atTop, E t ≤ K + 1 := by
  have hpoint : ∀ t, 1 ≤ t →
      E t ≤ K + (E 1 - K) * Real.exp (-p * (t - 1)) := by
    intro t ht
    have hcont : ContinuousOn E (Set.Icc (1 : ℝ) t) := by
      intro s hs
      exact (hderiv s (lt_of_lt_of_le zero_lt_one hs.1)).continuousAt.continuousWithinAt
    have hbound : ∀ s ∈ Set.Ico (1 : ℝ) t,
        deriv E s ≤ -p * E s + p * K := by
      intro s hs
      have hd := hdamp s (lt_of_lt_of_le zero_lt_one hs.1)
      have hd' := mul_le_mul_of_nonneg_left hd hp.le
      field_simp [hp.ne'] at hd'
      nlinarith
    have hgr := le_gronwallBound_of_liminf_deriv_right_le
      (f := E) (f' := fun s => deriv E s)
      (δ := E 1) (K := -p) (ε := p * K) (a := 1) (b := t)
      hcont
      (fun s hs r hr => by
        have hsder : HasDerivWithinAt E (deriv E s) (Set.Ici s) s :=
          (hderiv s (lt_of_lt_of_le zero_lt_one hs.1)).hasDerivWithinAt
        exact hsder.liminf_right_slope_le hr)
      (le_refl (E 1)) hbound t ⟨ht, le_rfl⟩
    rw [gronwallBound_of_K_ne_0 (neg_ne_zero.mpr hp.ne')] at hgr
    calc
      E t ≤ E 1 * Real.exp (-p * (t - 1)) +
          (p * K) / (-p) * (Real.exp (-p * (t - 1)) - 1) := hgr
      _ = K + (E 1 - K) * Real.exp (-p * (t - 1)) := by
        field_simp [hp.ne']
        ring
  let B : ℝ := |E 1 - K|
  have hlin : Tendsto (fun t : ℝ => -p * (t - 1)) atTop atBot := by
    have hbase : Tendsto (fun t : ℝ => (-p) * t + p) atTop atBot :=
      tendsto_atBot_add_const_right _ p
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hp))
    convert hbase using 1
    funext t
    ring
  have hexp : Tendsto (fun t : ℝ => Real.exp (-p * (t - 1)))
      atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hdecay : Tendsto
      (fun t : ℝ => B * Real.exp (-p * (t - 1))) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul hexp
  have hevlt : ∀ᶠ t : ℝ in atTop,
      B * Real.exp (-p * (t - 1)) < 1 :=
    (tendsto_order.1 hdecay).2 1 zero_lt_one
  filter_upwards [hevlt, eventually_ge_atTop (1 : ℝ)] with t hsmall ht
  have hmul :
      (E 1 - K) * Real.exp (-p * (t - 1)) ≤
        B * Real.exp (-p * (t - 1)) :=
    mul_le_mul_of_nonneg_right (le_abs_self (E 1 - K))
      (Real.exp_pos _).le
  exact (hpoint t ht).trans (by linarith)
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalDomain
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalIntegral_nonneg {L : ℝ} {f : ℝ → ℝ}
    (hL : 0 ≤ L) (hf : ∀ x ∈ Set.Icc 0 L, 0 ≤ f x) :
    0 ≤ ∫ x in (0 : ℝ)..L, f x :=
  intervalIntegral.integral_nonneg hL hf
end Chemotaxis.IntervalDomain
end
end

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma IsPaper2GlobalClassicalSolution.classical
    {D : _root_.Chemotaxis.Paper2.BoundedDomainData} {p : CM2Params} {T : ℝ}
    {u v : ℝ → D.Point → ℝ}
    (h : IsPaper2GlobalClassicalSolution D p u v) (hT : 0 < T) :
    IsPaper2ClassicalSolution D p T u v :=
  h T hT
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma IsPaper2Bounded.eventually_bound
    {D : _root_.Chemotaxis.Paper2.BoundedDomainData} {u : ℝ → D.Point → ℝ}
    (h : IsPaper2Bounded D u) :
    ∃ M, ∀ᶠ t in atTop, D.supNorm (u t) ≤ M :=
  h
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma chiBeta_denom_pos (p : CM2Params) :
    0 < max (2 : ℝ) (p.γ * (p.N : ℝ)) :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma chiBeta_pos_of_one_le_beta (p : CM2Params) (hβ : 1 ≤ p.β) :
    0 < chiBeta p := by
  unfold chiBeta
  have hnum : 0 < 2 * (2 * p.β - 1) := by nlinarith
  exact div_pos hnum (chiBeta_denom_pos p)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma lt_chiBeta_of_lt_min_half_sqrt
    (p : CM2Params) {chi : ℝ} (hβ : 1 ≤ p.β)
    (hchi : chi < min (chiBeta p / 2) (Real.sqrt (chiBeta p))) :
    chi < chiBeta p := by
  have hhalf : chi < chiBeta p / 2 := lt_of_lt_of_le hchi (min_le_left _ _)
  have hpos : 0 < chiBeta p := chiBeta_pos_of_one_le_beta p hβ
  nlinarith
end
end Chemotaxis.Paper2
end

section
open Filter Topology
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma minimalEquilibrium_fst_eq (p : CM2Params) (uStar : ℝ) :
    (minimalEquilibrium p uStar).1 = uStar := by
  rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma minimalEquilibrium_snd_pos
    (p : CM2Params) {uStar : ℝ} (huStar : 0 < uStar) :
    0 < (minimalEquilibrium p uStar).2 := by
  change 0 < p.ν / p.μ * uStar ^ p.γ
  exact mul_pos (div_pos p.hν p.hμ) (Real.rpow_pos_of_pos huStar _)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma minimalEquilibrium_elliptic_relation
    (p : CM2Params) (uStar : ℝ) :
    p.μ * (minimalEquilibrium p uStar).2 =
      p.ν * (minimalEquilibrium p uStar).1 ^ p.γ := by
  change p.μ * (p.ν / p.μ * uStar ^ p.γ) = p.ν * uStar ^ p.γ
  field_simp [ne_of_gt p.hμ]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma minimalEquilibrium_reaction_zero_of_a_b_zero
    (p : CM2Params) (uStar : ℝ) (ha : p.a = 0) (hb : p.b = 0) :
    (minimalEquilibrium p uStar).1 *
      (p.a - p.b * (minimalEquilibrium p uStar).1 ^ p.α) = 0 := by
  simp [minimalEquilibrium, ha, hb]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma PositiveGlobalBoundedSolution.classical
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v) :
    IsPaper2GlobalClassicalSolution D p u v :=
  h.1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma PositiveGlobalBoundedSolution.bounded
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v) :
    IsPaper2Bounded D u :=
  h.2.1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma PositiveGlobalBoundedSolution.pos
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v)
    {t : ℝ} {x : D.Point} (ht : 0 < t) (hx : x ∈ D.inside) :
    0 < u t x :=
  h.2.2 t x ht hx
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma paperCriticalSensitivitySet_nonempty
    (S : SpectralData) (p : CM2Params) (uStar vStar : ℝ) :
    (paperCriticalSensitivitySet S p uStar vStar).Nonempty := by
  refine ⟨sigmaCriticalChiPaperFormula p uStar vStar (S.eigenvalue 1), ?_⟩
  exact ⟨1, by norm_num, rfl⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma sigma_eq_base_add_chi_coeff
    (p : CM2Params) (uStar vStar lambdaN : ℝ) :
    sigma p uStar vStar lambdaN =
      sigmaBase p lambdaN +
        p.χ₀ * sigmaChemCoefficient p uStar vStar lambdaN := by
  unfold sigma sigmaBase sigmaChemCoefficient
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma sigmaChemCoefficient_pos
    (p : CM2Params) {uStar vStar lambdaN : ℝ}
    (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) (hlambda : 0 < lambdaN) :
    0 < sigmaChemCoefficient p uStar vStar lambdaN := by
  unfold sigmaChemCoefficient
  have hden_pos :
      0 < (1 + vStar) ^ p.β * (p.μ + lambdaN) := by
    exact mul_pos
      (Real.rpow_pos_of_pos (by linarith : 0 < 1 + vStar) _)
      (by linarith [p.hμ])
  have hnum_pos :
      0 < p.ν * p.γ * (uStar ^ (p.m + p.γ - 1) * lambdaN) := by
    exact mul_pos (mul_pos p.hν p.hγ)
      (mul_pos (Real.rpow_pos_of_pos huStar _) hlambda)
  exact div_pos hnum_pos hden_pos
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma sigmaCriticalChi_pos
    (p : CM2Params) {uStar vStar lambdaN : ℝ}
    (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) (hlambda : 0 < lambdaN) :
    0 < sigmaCriticalChi p uStar vStar lambdaN := by
  unfold sigmaCriticalChi
  have hnum : 0 < lambdaN + p.a * p.α := by
    nlinarith [hlambda, p.ha, p.hα]
  have hden : 0 < sigmaChemCoefficient p uStar vStar lambdaN :=
    sigmaChemCoefficient_pos p huStar hvStar hlambda
  exact div_pos hnum hden
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma sigmaCriticalChi_eq_paperFormula
    (p : CM2Params) {uStar vStar lambdaN : ℝ}
    (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) (hlambda : 0 < lambdaN) :
    sigmaCriticalChi p uStar vStar lambdaN =
      sigmaCriticalChiPaperFormula p uStar vStar lambdaN := by
  unfold sigmaCriticalChi sigmaChemCoefficient sigmaCriticalChiPaperFormula
  have hvpos : 0 < 1 + vStar := by linarith
  have hpowv : (1 + vStar) ^ p.β ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hvpos _)
  have hpowu : uStar ^ (p.m + p.γ - 1) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos huStar _)
  have hmulcoeff :
      p.ν * p.γ * uStar ^ (p.m + p.γ - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (ne_of_gt p.hν) (ne_of_gt p.hγ)) hpowu
  have hmulden :
      (1 + vStar) ^ p.β * (p.μ + lambdaN) ≠ 0 :=
    mul_ne_zero hpowv (ne_of_gt (by linarith [p.hμ, hlambda]))
  field_simp [hmulcoeff, hmulden, hpowv, hpowu, ne_of_gt hlambda,
    ne_of_gt p.hν, ne_of_gt p.hγ]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma sigmaCriticalChiPaperFormula_pos
    (p : CM2Params) {uStar vStar lambdaN : ℝ}
    (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) (hlambda : 0 < lambdaN) :
    0 < sigmaCriticalChiPaperFormula p uStar vStar lambdaN := by
  rw [← sigmaCriticalChi_eq_paperFormula p huStar hvStar hlambda]
  exact sigmaCriticalChi_pos p huStar hvStar hlambda
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma paperCriticalSensitivitySet_bddBelow
    (S : SpectralData) (p : CM2Params) (H : HasNeumannSpectrum S)
    {uStar vStar : ℝ} (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) :
    BddBelow (paperCriticalSensitivitySet S p uStar vStar) := by
  refine ⟨0, ?_⟩
  rintro χ ⟨n, hn, rfl⟩
  exact (sigmaCriticalChiPaperFormula_pos p huStar hvStar
    (H.eigenvalue_pos_of_ne_zero n hn)).le
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma sigmaCriticalChiPaperFormula_ge_firstNonzero_lower
    (S : SpectralData) (p : CM2Params)
    {uStar vStar : ℝ} (huStar : 0 < uStar) (hvStar : 0 ≤ vStar)
    {lambdaN : ℝ} (hlambda : 0 < lambdaN)
    (hfirst_le : S.firstNonzero ≤ lambdaN) :
    ((1 + vStar) ^ p.β /
        (p.ν * p.γ * uStar ^ (p.m + p.γ - 1))) *
      (p.μ + S.firstNonzero) ≤
        sigmaCriticalChiPaperFormula p uStar vStar lambdaN := by
  unfold sigmaCriticalChiPaperFormula
  let A :=
    (1 + vStar) ^ p.β /
      (p.ν * p.γ * uStar ^ (p.m + p.γ - 1))
  have hA_pos : 0 < A := by
    dsimp [A]
    exact div_pos
      (Real.rpow_pos_of_pos (by linarith : 0 < 1 + vStar) _)
      (mul_pos (mul_pos p.hν p.hγ)
        (Real.rpow_pos_of_pos huStar _))
  have hquad :
      p.μ + S.firstNonzero ≤
        ((lambdaN + p.a * p.α) * (p.μ + lambdaN) / lambdaN) := by
    rw [le_div_iff₀ hlambda]
    have haα_nonneg : 0 ≤ p.a * p.α :=
      mul_nonneg p.ha p.hα.le
    have hmul_left_nonneg : 0 ≤ p.μ + lambdaN := by linarith [p.hμ, hlambda]
    have hleft :
        (p.μ + S.firstNonzero) * lambdaN ≤
          (p.μ + lambdaN) * lambdaN := by
      nlinarith [hfirst_le, hlambda]
    have hright :
        (p.μ + lambdaN) * lambdaN ≤
          (p.μ + lambdaN) * (lambdaN + p.a * p.α) := by
      exact mul_le_mul_of_nonneg_left (by nlinarith [haα_nonneg]) hmul_left_nonneg
    nlinarith [hleft, hright]
  change A * (p.μ + S.firstNonzero) ≤
    A * ((lambdaN + p.a * p.α) * (p.μ + lambdaN) / lambdaN)
  exact mul_le_mul_of_nonneg_left hquad hA_pos.le
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The paper critical sensitivity is bounded below by the first nonzero
Neumann mode contribution.  This is the explicit estimate used to prove
positivity of `χ*`, exposed as a reusable theorem rather than hidden inside a
constants package field. -/
lemma paperCriticalSensitivity_ge_firstNonzero_lower
    (S : SpectralData) (p : CM2Params) (H : HasNeumannSpectrum S)
    {uStar vStar : ℝ} (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) :
    ((1 + vStar) ^ p.β /
        (p.ν * p.γ * uStar ^ (p.m + p.γ - 1))) *
      (p.μ + S.firstNonzero) ≤
        paperCriticalSensitivity S p uStar vStar := by
  unfold paperCriticalSensitivity
  refine le_csInf (paperCriticalSensitivitySet_nonempty S p uStar vStar) ?_
  rintro χ ⟨n, hn, rfl⟩
  exact sigmaCriticalChiPaperFormula_ge_firstNonzero_lower
    S p huStar hvStar
    (H.eigenvalue_pos_of_ne_zero n hn)
    (H.firstNonzero_le_eigenvalue n hn)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- First-mode lower bound for the critical sensitivity at the minimal
constant equilibrium. -/
lemma paperCriticalSensitivity_minimalEquilibrium_ge_firstNonzero_lower
    (S : SpectralData) (p : CM2Params) (H : HasNeumannSpectrum S)
    {uStar : ℝ} (huStar : 0 < uStar) :
    ((1 + (minimalEquilibrium p uStar).2) ^ p.β /
        (p.ν * p.γ *
          (minimalEquilibrium p uStar).1 ^ (p.m + p.γ - 1))) *
      (p.μ + S.firstNonzero) ≤
        paperCriticalSensitivity S p
          (minimalEquilibrium p uStar).1
          (minimalEquilibrium p uStar).2 :=
  paperCriticalSensitivity_ge_firstNonzero_lower S p H
    (by simpa [minimalEquilibrium_fst_eq] using huStar)
    (minimalEquilibrium_snd_pos p huStar).le
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma sigma_eq_chi_sub_critical_mul_coeff
    (p : CM2Params) (uStar vStar lambdaN : ℝ)
    (hcoeff :
      sigmaChemCoefficient p uStar vStar lambdaN ≠ 0) :
    sigma p uStar vStar lambdaN =
      (p.χ₀ - sigmaCriticalChi p uStar vStar lambdaN) *
        sigmaChemCoefficient p uStar vStar lambdaN := by
  rw [sigma_eq_base_add_chi_coeff]
  unfold sigmaBase sigmaCriticalChi
  field_simp [hcoeff]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma sigma_neg_of_chi_lt_sigmaCriticalChi
    (p : CM2Params) {uStar vStar lambdaN : ℝ}
    (hcoeff : 0 < sigmaChemCoefficient p uStar vStar lambdaN)
    (hχ : p.χ₀ < sigmaCriticalChi p uStar vStar lambdaN) :
    sigma p uStar vStar lambdaN < 0 := by
  rw [sigma_eq_chi_sub_critical_mul_coeff p uStar vStar lambdaN
    (ne_of_gt hcoeff)]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hχ) hcoeff
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma BelowAllLinearCriticalThresholds_of_chi_lt_paperCriticalSensitivity
    (S : SpectralData) (p : CM2Params) (H : HasNeumannSpectrum S)
    {uStar vStar : ℝ}
    (hχ : p.χ₀ < paperCriticalSensitivity S p uStar vStar)
    (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) :
    BelowAllLinearCriticalThresholds S p uStar vStar := by
  intro n hn
  have hbdd :
      BddBelow (paperCriticalSensitivitySet S p uStar vStar) :=
    paperCriticalSensitivitySet_bddBelow S p H huStar hvStar
  have hmem :
      sigmaCriticalChiPaperFormula p uStar vStar (S.eigenvalue n) ∈
        paperCriticalSensitivitySet S p uStar vStar :=
    ⟨n, hn, rfl⟩
  have hinf_le :
      paperCriticalSensitivity S p uStar vStar ≤
        sigmaCriticalChiPaperFormula p uStar vStar (S.eigenvalue n) := by
    unfold paperCriticalSensitivity
    exact csInf_le hbdd hmem
  have hχ_mode :
      p.χ₀ <
        sigmaCriticalChiPaperFormula p uStar vStar (S.eigenvalue n) :=
    lt_of_lt_of_le hχ hinf_le
  rw [sigmaCriticalChi_eq_paperFormula p huStar hvStar
    (H.eigenvalue_pos_of_ne_zero n hn)]
  exact hχ_mode
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma LinearlyStable_of_chi_lt_sigmaCriticalChi
    (S : SpectralData) (p : CM2Params) {uStar vStar : ℝ}
    (H : HasNeumannSpectrum S)
    (huStar : 0 < uStar) (hvStar : 0 ≤ vStar)
    (hχ :
      ∀ n : ℕ, n ≠ 0 →
        p.χ₀ < sigmaCriticalChi p uStar vStar (S.eigenvalue n)) :
    LinearlyStable S p uStar vStar := by
  intro n hn
  have hcoeff :
      0 < sigmaChemCoefficient p uStar vStar (S.eigenvalue n) :=
    sigmaChemCoefficient_pos p huStar hvStar
      (H.eigenvalue_pos_of_ne_zero n hn)
  exact sigma_neg_of_chi_lt_sigmaCriticalChi p hcoeff (hχ n hn)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma minimalEquilibrium_linearlyStable_of_chi_lt_sigmaCriticalChi_neumann
    (S : SpectralData) (p : CM2Params) {uStar : ℝ}
    (H : HasNeumannSpectrum S) (huStar : 0 < uStar)
    (hχ :
      ∀ n : ℕ, n ≠ 0 →
        p.χ₀ <
          sigmaCriticalChi p
            (minimalEquilibrium p uStar).1
            (minimalEquilibrium p uStar).2
            (S.eigenvalue n)) :
    let eq := minimalEquilibrium p uStar
    LinearlyStable S p eq.1 eq.2 := by
  dsimp
  exact LinearlyStable_of_chi_lt_sigmaCriticalChi S p H
    huStar
    (minimalEquilibrium_snd_pos p huStar).le
    hχ
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma minimalEquilibrium_linearlyStable_of_belowAll_neumann
    (S : SpectralData) (p : CM2Params) {uStar : ℝ}
    (H : HasNeumannSpectrum S) (huStar : 0 < uStar)
    (hχ :
      BelowAllLinearCriticalThresholds S p
        (minimalEquilibrium p uStar).1
        (minimalEquilibrium p uStar).2) :
    let eq := minimalEquilibrium p uStar
    LinearlyStable S p eq.1 eq.2 := by
  exact minimalEquilibrium_linearlyStable_of_chi_lt_sigmaCriticalChi_neumann
    S p H huStar hχ
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma minimalEquilibrium_belowAllLinearCriticalThresholds_of_chi_lt_paperCriticalSensitivity
    (S : SpectralData) (p : CM2Params) {uStar : ℝ}
    (H : HasNeumannSpectrum S) (huStar : 0 < uStar)
    (hχ :
      p.χ₀ <
        paperCriticalSensitivity S p
          (minimalEquilibrium p uStar).1
          (minimalEquilibrium p uStar).2) :
    let eq := minimalEquilibrium p uStar
    BelowAllLinearCriticalThresholds S p eq.1 eq.2 := by
  dsimp
  exact BelowAllLinearCriticalThresholds_of_chi_lt_paperCriticalSensitivity
    S p H hχ huStar
    (minimalEquilibrium_snd_pos p huStar).le
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma minimalEquilibrium_linearlyStable_of_chi_lt_paperCriticalSensitivity_neumann
    (S : SpectralData) (p : CM2Params) {uStar : ℝ}
    (H : HasNeumannSpectrum S) (huStar : 0 < uStar)
    (hχ :
      p.χ₀ <
        paperCriticalSensitivity S p
          (minimalEquilibrium p uStar).1
          (minimalEquilibrium p uStar).2) :
    let eq := minimalEquilibrium p uStar
    LinearlyStable S p eq.1 eq.2 := by
  exact minimalEquilibrium_linearlyStable_of_belowAll_neumann S p H huStar
    (minimalEquilibrium_belowAllLinearCriticalThresholds_of_chi_lt_paperCriticalSensitivity
      S p H huStar hχ)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma betaTilde_eq_zero_of_beta_le_half {beta : ℝ}
    (hbeta : beta ≤ (1 / 2 : ℝ)) :
    betaTilde beta = 0 := by
  unfold betaTilde
  apply positivePart_eq_zero_of_nonpos
  exact le_trans (min_le_right _ _) (by linarith)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma chiMinimal1Formula_le_min_half_sqrt
    (p : CM2Params) (lambdaStar uStar uBar vLower : ℝ) :
    chiMinimal1Formula p lambdaStar uStar uBar vLower ≤
      min (chiBeta p / 2) (Real.sqrt (chiBeta p)) := by
  unfold chiMinimal1Formula
  exact min_le_left _ _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma chiMinimal2Formula_le_min_half_sqrt
    (p : CM2Params) (uBar vLower : ℝ) :
    chiMinimal2Formula p uBar vLower ≤
      min (chiBeta p / 2) (Real.sqrt (chiBeta p)) := by
  unfold chiMinimal2Formula
  exact min_le_left _ _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma chi_lt_chiBeta_of_lt_chiMinimal1Formula
    (p : CM2Params) {chi lambdaStar uStar uBar vLower : ℝ}
    (hβ : 1 ≤ p.β)
    (hchi : chi < chiMinimal1Formula p lambdaStar uStar uBar vLower) :
    chi < chiBeta p :=
  lt_chiBeta_of_lt_min_half_sqrt p hβ
    (lt_of_lt_of_le hchi
      (chiMinimal1Formula_le_min_half_sqrt p lambdaStar uStar uBar vLower))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma chi_lt_chiBeta_of_lt_chiMinimal2Formula
    (p : CM2Params) {chi uBar vLower : ℝ}
    (hβ : 1 ≤ p.β)
    (hchi : chi < chiMinimal2Formula p uBar vLower) :
    chi < chiBeta p :=
  lt_chiBeta_of_lt_min_half_sqrt p hβ
    (lt_of_lt_of_le hchi
      (chiMinimal2Formula_le_min_half_sqrt p uBar vLower))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma MinimalGlobalStabilityFormulaCondition.chi_lt_chiBeta
    {p : CM2Params} {uStar uBar vLower : ℝ}
    (hβ : 1 ≤ p.β)
    (h : MinimalGlobalStabilityFormulaCondition p uStar uBar vLower) :
    p.χ₀ < chiBeta p := by
  rcases h with h | h
  · exact chi_lt_chiBeta_of_lt_chiMinimal1Formula p hβ h.2
  · exact chi_lt_chiBeta_of_lt_chiMinimal2Formula p hβ h.2.2
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The mass-parametrized equilibrium is a constant PDE equilibrium when the
reaction coefficients vanish. -/
theorem paper3ConstantEquilibrium_minimal
    (p : CM2Params) (ha : p.a = 0) (hb : p.b = 0)
    (uStar : ℝ) (huStar : 0 < uStar) :
    Paper3ConstantEquilibrium p
      (minimalEquilibrium p uStar).1
      (minimalEquilibrium p uStar).2 := by
  exact
    { u_pos := by simpa [minimalEquilibrium] using huStar
      v_nonneg := (minimalEquilibrium_snd_pos p huStar).le
      reaction_eq_zero :=
        minimalEquilibrium_reaction_zero_of_a_b_zero p uStar ha hb
      elliptic_relation := minimalEquilibrium_elliptic_relation p uStar }
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Topology
open Set
open Chemotaxis.IntervalDomain
open scoped Interval
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The entropy-density derivative is nonnegative to the right of `u*`. -/
theorem chemotaxisEntropyIntegrand_nonneg_of_ge
    {m uStar s : ℝ} (hm : (1 / 2 : ℝ) ≤ m)
    (huStar : 0 < uStar) (hs : 0 < s) (huStar_le : uStar ≤ s) :
    0 ≤ chemotaxisEntropyIntegrand m uStar s := by
  have hq : 0 ≤ 2 * m - 1 := by linarith
  have hratio : uStar / s ≤ 1 := by
    rw [div_le_iff₀ hs]
    simpa using huStar_le
  have hratio_nonneg : 0 ≤ uStar / s := div_nonneg huStar.le hs.le
  have hpow : (uStar / s) ^ (2 * m - 1) ≤ (1 : ℝ) := by
    simpa using Real.rpow_le_rpow hratio_nonneg hratio hq
  unfold chemotaxisEntropyIntegrand
  exact sub_nonneg.mpr hpow
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The entropy-density derivative is nonpositive to the left of `u*`. -/
theorem chemotaxisEntropyIntegrand_nonpos_of_le
    {m uStar s : ℝ} (hm : (1 / 2 : ℝ) ≤ m)
    (_huStar : 0 < uStar) (hs : 0 < s) (hs_le : s ≤ uStar) :
    chemotaxisEntropyIntegrand m uStar s ≤ 0 := by
  have hq : 0 ≤ 2 * m - 1 := by linarith
  have hratio : 1 ≤ uStar / s := by
    rw [le_div_iff₀ hs]
    simpa using hs_le
  have hpow : (1 : ℝ) ≤ (uStar / s) ^ (2 * m - 1) := by
    simpa using Real.rpow_le_rpow zero_le_one hratio hq
  unfold chemotaxisEntropyIntegrand
  exact sub_nonpos.mpr hpow
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The scalar entropy density is nonnegative on the positive axis when
`2m-1 ≥ 0`.  This is the one-dimensional Lyapunov positivity statement. -/
theorem chemotaxisEntropyDensity_nonneg
    {m uStar s : ℝ} (hm : (1 / 2 : ℝ) ≤ m)
    (huStar : 0 < uStar) (hs : 0 < s) :
    0 ≤ chemotaxisEntropyDensity m uStar s := by
  by_cases hright : uStar ≤ s
  · unfold chemotaxisEntropyDensity
    exact intervalIntegral.integral_nonneg hright
      (fun tau ht =>
        chemotaxisEntropyIntegrand_nonneg_of_ge hm huStar
          (lt_of_lt_of_le huStar ht.1) ht.1)
  · have hleft : s ≤ uStar := le_of_not_ge hright
    unfold chemotaxisEntropyDensity
    rw [intervalIntegral.integral_symm]
    rw [neg_nonneg]
    rw [← neg_nonneg]
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hleft
      (fun tau ht =>
        neg_nonneg.mpr
          (chemotaxisEntropyIntegrand_nonpos_of_le hm huStar
            (lt_of_lt_of_le hs ht.1) ht.2))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise nonnegativity of the signal-energy integrand. -/
theorem signalEnergyIntegrand_nonneg
    {mu w grad : ℝ} (hmu : 0 ≤ mu) :
    0 ≤ mu * w ^ 2 + grad ^ 2 := by
  nlinarith [mul_nonneg hmu (sq_nonneg w), sq_nonneg grad]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The signal energy is nonnegative once the domain integral preserves
nonnegative functions.

Point 17 status: conditional theorem, state ③, for the same abstract-domain
reason as `chemotaxisThetaDissipation_nonneg_of_integral_nonneg`. -/
theorem chemotaxisSignalEnergy_nonneg_of_integral_nonneg
    {D : BoundedDomainData} {mu vStar : ℝ}
    {v : ℝ → D.Point → ℝ} {t : ℝ}
    (hintegral_nonneg :
      ∀ f : D.Point → ℝ, (∀ x, 0 ≤ f x) → 0 ≤ D.integral f)
    (hmu : 0 ≤ mu) :
    0 ≤ chemotaxisSignalEnergy D mu vStar v t := by
  exact hintegral_nonneg _ (fun x =>
    signalEnergyIntegrand_nonneg (mu := mu)
      (w := v t x - vStar)
      (grad := D.gradNorm (fun y => v t y - vStar) x) hmu)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The concrete unit interval integral preserves nonnegative functions. -/
theorem intervalDomain_integral_nonneg
    (f : intervalDomain.Point → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    0 ≤ intervalDomain.integral f := by
  change 0 ≤ intervalDomainIntegral f
  unfold intervalDomainIntegral
  refine intervalIntegral_nonneg (L := 1) (by norm_num) ?_
  intro x hx
  unfold intervalDomainLift
  simpa [hx] using hf ⟨x, hx⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The concrete unit-interval integral only needs nonnegativity on the
interior; endpoint values are ignored by Lebesgue integration. -/
theorem intervalDomain_integral_nonneg_of_inside_nonneg
    (f : intervalDomain.Point → ℝ)
    (hf : ∀ x : intervalDomain.Point, x ∈ intervalDomain.inside → 0 ≤ f x) :
    0 ≤ intervalDomain.integral f := by
  change 0 ≤ intervalDomainIntegral f
  unfold intervalDomainIntegral
  refine intervalIntegral.integral_nonneg_of_ae_restrict
    (a := (0 : ℝ)) (b := 1) (μ := MeasureTheory.volume) (by norm_num) ?_
  rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc
    (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1)]
  exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr <|
    Eventually.of_forall fun x hx => by
      have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
      unfold intervalDomainLift
      simpa [hxIcc] using hf ⟨x, hxIcc⟩ hx
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Concrete interval-domain entropy-functional nonnegativity from positivity
only on the interior.  Endpoint values are irrelevant to the interval integral. -/
theorem intervalDomain_chemotaxisEntropyFunctional_nonneg_of_inside_pos
    {m uStar : ℝ} {u : ℝ → intervalDomain.Point → ℝ} {t : ℝ}
    (hm : (1 / 2 : ℝ) ≤ m) (huStar : 0 < uStar)
    (hu_pos : ∀ x, x ∈ intervalDomain.inside → 0 < u t x) :
    0 ≤ chemotaxisEntropyFunctional intervalDomain m uStar u t := by
  exact intervalDomain_integral_nonneg_of_inside_nonneg _
    (fun x hx => chemotaxisEntropyDensity_nonneg hm huStar (hu_pos x hx))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Concrete interval-domain entropy-functional nonnegativity discharged from a
positive global bounded solution.  No endpoint positivity hypothesis is needed
because the interval integral ignores endpoints. -/
theorem
    intervalDomain_chemotaxisEntropyFunctional_nonneg_of_positiveGlobalBoundedSolution
    {p : CM2Params} {m uStar t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hm : (1 / 2 : ℝ) ≤ m) (huStar : 0 < uStar)
    (huv : PositiveGlobalBoundedSolution intervalDomain p u v)
    (ht : 0 < t) :
    0 ≤ chemotaxisEntropyFunctional intervalDomain m uStar u t :=
  intervalDomain_chemotaxisEntropyFunctional_nonneg_of_inside_pos
    hm huStar (fun x hx => huv.pos (t := t) (x := x) ht hx)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Concrete interval-domain signal-energy nonnegativity. -/
theorem intervalDomain_chemotaxisSignalEnergy_nonneg
    {mu vStar : ℝ} {v : ℝ → intervalDomain.Point → ℝ} {t : ℝ}
    (hmu : 0 ≤ mu) :
    0 ≤ chemotaxisSignalEnergy intervalDomain mu vStar v t :=
  chemotaxisSignalEnergy_nonneg_of_integral_nonneg
    intervalDomain_integral_nonneg hmu
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The elementary coefficient inequality used in Lemma A.8. -/
 theorem two_beta_sub_one_le_youngCoefficient
    {beta : ℝ} (hbeta : 1 ≤ beta) :
    2 * beta - 1 ≤ beta * (beta / (beta - 1)) ^ (beta - 1) := by
  rcases eq_or_lt_of_le hbeta with rfl | hbeta
  · norm_num
  have hbeta0 : 0 < beta := lt_trans zero_lt_one hbeta
  have hsub0 : 0 < beta - 1 := sub_pos.mpr hbeta
  let q : ℝ := (beta - 1) / beta
  have hq0 : 0 < q := div_pos hsub0 hbeta0
  have hq1 : q < 1 := by
    dsimp [q]
    rw [div_lt_one hbeta0]
    linarith
  have hweight0 : 0 ≤ 1 / beta := by positivity
  have hweights : q + 1 / beta = 1 := by
    dsimp [q]
    field_simp [hbeta0.ne']
    ring
  have hqplus0 : 0 ≤ 1 + q := by linarith
  have hamgm := Real.geom_mean_le_arith_mean2_weighted
    hq0.le hweight0 hq0.le hqplus0 hweights
  have harith : q * q + (1 / beta) * (1 + q) = 1 := by
    dsimp [q]
    field_simp [hbeta0.ne']
    ring
  rw [harith] at hamgm
  have hleft0 : 0 ≤ q ^ q * (1 + q) ^ (1 / beta) :=
    mul_nonneg (Real.rpow_nonneg hq0.le _) (Real.rpow_nonneg hqplus0 _)
  have hraised := Real.rpow_le_rpow hleft0 hamgm hbeta0.le
  have hqmul : q * beta = beta - 1 := by
    dsimp [q]
    field_simp [hbeta0.ne']
  have hinvmul : (1 / beta) * beta = 1 := by
    field_simp [hbeta0.ne']
  have hpower :
      (q ^ q * (1 + q) ^ (1 / beta)) ^ beta =
        q ^ (beta - 1) * (1 + q) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hq0.le _)
        (Real.rpow_nonneg hqplus0 _),
      ← Real.rpow_mul hq0.le, ← Real.rpow_mul hqplus0,
      hqmul, hinvmul, Real.rpow_one]
  have hqbound : q ^ (beta - 1) * (1 + q) ≤ 1 := by
    rw [hpower] at hraised
    simpa using hraised
  have hqpow0 : 0 < q ^ (beta - 1) := Real.rpow_pos_of_pos hq0 _
  have hratio : 1 + q ≤ (q ^ (beta - 1))⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hqpow0]
    simpa [mul_comm] using hqbound
  have hbase : beta / (beta - 1) = q⁻¹ := by
    dsimp [q]
    field_simp [hbeta0.ne', hsub0.ne']
  have hcoef : 1 + q ≤ (beta / (beta - 1)) ^ (beta - 1) := by
    rw [hbase, Real.inv_rpow hq0.le]
    exact hratio
  have hidentity : beta * (1 + q) = 2 * beta - 1 := by
    dsimp [q]
    field_simp [hbeta0.ne']
    ring
  rw [← hidentity]
  exact mul_le_mul_of_nonneg_left hcoef hbeta0.le
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- For `beta ≥ 1`, the coefficient occurring in the minimal threshold obeys
`(2 beta - 1) v ≤ (1+v)^beta` for every nonnegative signal level. -/
theorem two_beta_sub_one_mul_le_one_add_rpow
    {beta v : ℝ} (hbeta : 1 ≤ beta) (hv : 0 ≤ v) :
    (2 * beta - 1) * v ≤ (1 + v) ^ beta := by
  rcases eq_or_lt_of_le hbeta with rfl | hbeta
  · norm_num
  have hbeta0 : 0 < beta := lt_trans zero_lt_one hbeta
  have hsub0 : 0 < beta - 1 := sub_pos.mpr hbeta
  let q : ℝ := (beta - 1) / beta
  have hq0 : 0 < q := div_pos hsub0 hbeta0
  have hweight0 : 0 ≤ 1 / beta := by positivity
  have hweights : q + 1 / beta = 1 := by
    dsimp [q]
    field_simp [hbeta0.ne']
    ring
  have hpone0 : 0 ≤ beta / (beta - 1) := (div_pos hbeta0 hsub0).le
  have hptwo0 : 0 ≤ beta * v := mul_nonneg hbeta0.le hv
  have hamgm := Real.geom_mean_le_arith_mean2_weighted
    hq0.le hweight0 hpone0 hptwo0 hweights
  have harith :
      q * (beta / (beta - 1)) + (1 / beta) * (beta * v) = 1 + v := by
    dsimp [q]
    field_simp [hbeta0.ne', hsub0.ne']
  rw [harith] at hamgm
  have hleft0 :
      0 ≤ (beta / (beta - 1)) ^ q * (beta * v) ^ (1 / beta) :=
    mul_nonneg (Real.rpow_nonneg hpone0 _ ) (Real.rpow_nonneg hptwo0 _)
  have hraised := Real.rpow_le_rpow hleft0 hamgm hbeta0.le
  have hqmul : q * beta = beta - 1 := by
    dsimp [q]
    field_simp [hbeta0.ne']
  have hinvmul : (1 / beta) * beta = 1 := by
    field_simp [hbeta0.ne']
  have hpower :
      ((beta / (beta - 1)) ^ q * (beta * v) ^ (1 / beta)) ^ beta =
        (beta / (beta - 1)) ^ (beta - 1) * (beta * v) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hpone0 _)
        (Real.rpow_nonneg hptwo0 _),
      ← Real.rpow_mul hpone0, ← Real.rpow_mul hptwo0,
      hqmul, hinvmul, Real.rpow_one]
  have hyoung :
      (beta / (beta - 1)) ^ (beta - 1) * (beta * v) ≤
        (1 + v) ^ beta := by
    rw [hpower] at hraised
    exact hraised
  have hcoef := two_beta_sub_one_le_youngCoefficient hbeta.le
  have hscaled := mul_le_mul_of_nonneg_right hcoef hv
  calc
    (2 * beta - 1) * v ≤
        (beta * (beta / (beta - 1)) ^ (beta - 1)) * v := hscaled
    _ = (beta / (beta - 1)) ^ (beta - 1) * (beta * v) := by ring
    _ ≤ (1 + v) ^ beta := hyoung
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On the one-dimensional minimal branch, the half-threshold appearing in
Lemma A.8 lies below the actual discrete critical sensitivity.  The factor
`1 / 2` is essential: the corresponding statement with `chiBeta p` in place
of `chiBeta p / 2` is not the paper's comparison. -/
theorem chiBeta_half_le_paperCriticalSensitivity_minimal_unitInterval
    (p : CM2Params) {uStar : ℝ}
    (hN : p.N = 1) (hm : p.m = 1)
    (hbeta : 1 ≤ p.β) (huStar : 0 < uStar) :
    chiBeta p / 2 ≤
      paperCriticalSensitivity unitIntervalNeumannSpectrum p
        (minimalEquilibrium p uStar).1
        (minimalEquilibrium p uStar).2 := by
  let vStar := (minimalEquilibrium p uStar).2
  have hvStar : 0 < vStar := by
    simpa [vStar] using minimalEquilibrium_snd_pos p huStar
  have hnum : 0 ≤ 2 * p.β - 1 := by linarith
  have hdenEq :
      max (2 : ℝ) (p.γ * (p.N : ℝ)) = max 2 p.γ := by
    rw [hN]
    norm_num
  have hmaxPos : 0 < max (2 : ℝ) p.γ :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hhalf : chiBeta p / 2 ≤ (2 * p.β - 1) / p.γ := by
    have hdiv :
        (2 * p.β - 1) / max 2 p.γ ≤
          (2 * p.β - 1) / p.γ :=
      div_le_div_of_nonneg_left hnum p.hγ (le_max_right _ _)
    rw [chiBeta, hdenEq]
    calc
      (2 * (2 * p.β - 1) / max 2 p.γ) / 2 =
          (2 * p.β - 1) / max 2 p.γ := by
            field_simp [ne_of_gt hmaxPos]
      _ ≤ (2 * p.β - 1) / p.γ := hdiv
  have hyoung :
      (2 * p.β - 1) * vStar ≤ (1 + vStar) ^ p.β :=
    two_beta_sub_one_mul_le_one_add_rpow hbeta hvStar.le
  have hratio :
      (2 * p.β - 1) / p.γ ≤
        (1 + vStar) ^ p.β / (p.γ * vStar) := by
    have hden : 0 < p.γ * vStar := mul_pos p.hγ hvStar
    calc
      (2 * p.β - 1) / p.γ =
          ((2 * p.β - 1) * vStar) / (p.γ * vStar) := by
            field_simp [ne_of_gt p.hγ, ne_of_gt hvStar]
      _ ≤ (1 + vStar) ^ p.β / (p.γ * vStar) :=
        (div_le_div_iff_of_pos_right hden).2 hyoung
  let A : ℝ :=
    (1 + vStar) ^ p.β /
      (p.ν * p.γ * uStar ^ (p.m + p.γ - 1))
  have hA : 0 ≤ A := by
    dsimp [A]
    exact div_nonneg
      (Real.rpow_nonneg (by linarith [hvStar]) _)
      (mul_pos (mul_pos p.hν p.hγ)
        (Real.rpow_pos_of_pos huStar _)).le
  have hratioEq :
      (1 + vStar) ^ p.β / (p.γ * vStar) = A * p.μ := by
    have hpow : uStar ^ (p.m + p.γ - 1) = uStar ^ p.γ := by
      rw [hm]
      ring_nf
    have hvrel : p.μ * vStar = p.ν * uStar ^ p.γ := by
      simpa [vStar, minimalEquilibrium_fst_eq] using
        minimalEquilibrium_elliptic_relation p uStar
    have hvEq : vStar = p.ν * uStar ^ p.γ / p.μ := by
      apply (eq_div_iff (ne_of_gt p.hμ)).2
      nlinarith [hvrel]
    dsimp [A]
    rw [hpow, hvEq]
    field_simp [ne_of_gt p.hμ, ne_of_gt p.hν, ne_of_gt p.hγ,
      ne_of_gt (Real.rpow_pos_of_pos huStar p.γ)]
  have hcritical :=
    paperCriticalSensitivity_minimalEquilibrium_ge_firstNonzero_lower
      unitIntervalNeumannSpectrum p
      unitIntervalNeumannSpectrum_hasNeumannSpectrum huStar
  have hAstep :
      A * p.μ ≤ A * (p.μ + unitIntervalNeumannSpectrum.firstNonzero) := by
    exact mul_le_mul_of_nonneg_left
      (by linarith [unitIntervalNeumannSpectrum_hasNeumannSpectrum.firstNonzero_pos]) hA
  calc
    chiBeta p / 2 ≤ (2 * p.β - 1) / p.γ := hhalf
    _ ≤ (1 + vStar) ^ p.β / (p.γ * vStar) := hratio
    _ = A * p.μ := hratioEq
    _ ≤ A * (p.μ + unitIntervalNeumannSpectrum.firstNonzero) := hAstep
    _ ≤ paperCriticalSensitivity unitIntervalNeumannSpectrum p
          (minimalEquilibrium p uStar).1
          (minimalEquilibrium p uStar).2 := by
      simpa [A, vStar, minimalEquilibrium_fst_eq] using hcritical
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Both explicit minimal thresholds are bounded by `chiBeta / 2`, exactly as
they are defined in `(2.22)` and `(2.23)`. -/
theorem MinimalGlobalStabilityFormulaCondition.chi_lt_chiBeta_half
    {p : CM2Params} {uStar uBar vLower : ℝ}
    (h : MinimalGlobalStabilityFormulaCondition p uStar uBar vLower) :
    p.χ₀ < chiBeta p / 2 := by
  rcases h with h | h
  · exact h.2.trans_le
      ((chiMinimal1Formula_le_min_half_sqrt
        p 1 uStar uBar vLower).trans (min_le_left _ _))
  · exact h.2.2.trans_le
      ((chiMinimal2Formula_le_min_half_sqrt
        p uBar vLower).trans (min_le_left _ _))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The paper's two minimal formula branches imply the actual discrete
linear-stability condition on the one-dimensional Neumann interval. -/
theorem MinimalGlobalStabilityFormulaCondition.linearlyStable_unitInterval
    (p : CM2Params) {uStar uBar vLower : ℝ}
    (hN : p.N = 1) (hm : p.m = 1)
    (hbeta : 1 ≤ p.β) (huStar : 0 < uStar)
    (h : MinimalGlobalStabilityFormulaCondition p uStar uBar vLower) :
    let eq := minimalEquilibrium p uStar
    LinearlyStable unitIntervalNeumannSpectrum p eq.1 eq.2 := by
  exact
    minimalEquilibrium_linearlyStable_of_chi_lt_paperCriticalSensitivity_neumann
      unitIntervalNeumannSpectrum p
      unitIntervalNeumannSpectrum_hasNeumannSpectrum huStar
      (h.chi_lt_chiBeta_half.trans_le
        (chiBeta_half_le_paperCriticalSensitivity_minimal_unitInterval
          p hN hm hbeta huStar))
end
end Chemotaxis.Paper3
end

section
open MeasureTheory Filter Topology Set
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Choosing a ball inside `(0,T)`.**  If `τ ∈ Ioo 0 T` then there is a
positive radius `δ` with `Metric.ball τ δ ⊆ Ioo 0 T`.  This is the geometric
fact that makes the localization work: on this ball, every time is an interior
time, so the `.2.2.2.1` differentiability conjunct of
`intervalDomainClassicalRegularity` applies at *every* `s` in the ball, giving
the (D1) hypothesis of `intervalIntegral_hasDerivAt_time_of_local`. -/
theorem exists_ball_subset_Ioo
    {τ T : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball τ δ ⊆ Set.Ioo (0 : ℝ) T := by
  have hopen : IsOpen (Set.Ioo (0 : ℝ) T) := isOpen_Ioo
  obtain ⟨δ, hδpos, hsub⟩ := Metric.isOpen_iff.mp hopen τ hτ
  exact ⟨δ, hδpos, hsub⟩
end Chemotaxis.IntervalUnderIntegralLeibniz
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainEnergyStep
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The Neumann endpoint contribution vanishes when `f` genuinely satisfies the
Neumann boundary condition (one-sided derivative `0` at both endpoints). -/
theorem intervalDomain_neumannBoundaryTerm_eq_zero
    (test f : intervalDomain.Point → ℝ)
    (hNeuR : intervalDomain.normalDeriv f intervalDomainRightEndpoint = 0)
    (hNeuL : intervalDomain.normalDeriv f intervalDomainLeftEndpoint = 0) :
    intervalDomainNeumannBoundaryTerm test f = 0 := by
  unfold intervalDomainNeumannBoundaryTerm
  rw [hNeuR, hNeuL]
  ring
end Chemotaxis.Paper2.IntervalDomainEnergyStep
end
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A finite family of strictly negative nonzero modes admits a uniform
positive gap. -/
 theorem finite_nonzero_uniform_gap
    (f : ℕ → ℝ) (hneg : ∀ n : ℕ, n ≠ 0 → f n < 0) :
    ∀ N : ℕ, ∃ rate > 0, ∀ n : ℕ, n < N → n ≠ 0 → f n ≤ -rate := by
  intro N
  induction N with
  | zero =>
      exact ⟨1, one_pos, by intro n hn; omega⟩
  | succ N ih =>
      rcases ih with ⟨rate, hrate, hfinite⟩
      by_cases hN0 : N = 0
      · refine ⟨rate, hrate, ?_⟩
        intro n hn hne
        have hn0 : n = 0 := by omega
        exact False.elim (hne hn0)
      · let nextRate : ℝ := min rate (-f N)
        have hnext : 0 < nextRate := by
          exact lt_min hrate (neg_pos.mpr (hneg N hN0))
        refine ⟨nextRate, hnext, ?_⟩
        intro n hn hne
        have hnle : n ≤ N := Nat.lt_succ_iff.mp hn
        rcases eq_or_lt_of_le hnle with hEq | hlt
        · subst n
          have hle : nextRate ≤ -f N := min_le_right _ _
          linarith
        · have hmode := hfinite n hlt hne
          have hle : nextRate ≤ rate := min_le_left _ _
          linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Modewise stability on the unit interval yields a positive uniform gap on
all nonzero modes.  This is the new linear extraction needed by the nonlinear
Duhamel argument. -/
theorem unitIntervalLinearMassSpectralGap_of_linearlyStable
    (p : CM2Params) {uStar vStar : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hstable : LinearlyStable unitIntervalNeumannSpectrum p uStar vStar) :
    ∃ rate > 0,
      UnitIntervalLinearMassSpectralGap p uStar vStar rate := by
  let A : ℝ :=
    p.χ₀ * p.ν * p.γ * uStar ^ (p.m + p.γ - 1) /
      (1 + vStar) ^ p.β
  have hpiSqPos : 0 < Real.pi ^ 2 :=
    sq_pos_of_ne_zero (ne_of_gt Real.pi_pos)
  obtain ⟨N, hN⟩ := exists_nat_gt ((|A| + 1) / (Real.pi ^ 2))
  have hAN : |A| + 1 < (N : ℝ) * Real.pi ^ 2 := by
    exact (div_lt_iff₀ hpiSqPos).mp hN
  have hNpos : 0 < N := by
    by_contra hnot
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos hnot
    subst N
    norm_num at hAN
    linarith [abs_nonneg A]
  have htail :
      ∀ n : ℕ, N ≤ n →
        unitIntervalLinearizedGrowth p uStar vStar n ≤ -1 := by
    intro n hn
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hNnMul :
        (N : ℝ) * Real.pi ^ 2 ≤ (n : ℝ) * Real.pi ^ 2 :=
      mul_le_mul_of_nonneg_right hNn hpiSqPos.le
    have hAn : |A| + 1 < (n : ℝ) * Real.pi ^ 2 :=
      lt_of_lt_of_le hAN hNnMul
    have hn1 : (1 : ℝ) ≤ n := by
      exact_mod_cast (Nat.succ_le_of_lt (lt_of_lt_of_le hNpos hn))
    have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hsqpi :
        (n : ℝ) * Real.pi ^ 2 ≤ (n : ℝ) ^ 2 * Real.pi ^ 2 :=
      mul_le_mul_of_nonneg_right hnsq hpiSqPos.le
    have hlambda : |A| + 1 ≤ unitIntervalNeumannSpectrum.eigenvalue n := by
      dsimp [unitIntervalNeumannSpectrum]
      exact (le_of_lt hAn).trans hsqpi
    have hsigma :=
      sigma_le_neg_lambda_add_abs_chemMultiplier p (uStar := uStar) heq.v_nonneg
        (unitIntervalNeumannSpectrum_hasNeumannSpectrum.eigenvalue_nonneg n)
    change unitIntervalLinearizedGrowth p uStar vStar n ≤ -1
    change sigma p uStar vStar
      (unitIntervalNeumannSpectrum.eigenvalue n) ≤ -1
    change |A| + 1 ≤ unitIntervalNeumannSpectrum.eigenvalue n at hlambda
    change sigma p uStar vStar
      (unitIntervalNeumannSpectrum.eigenvalue n) ≤
        -unitIntervalNeumannSpectrum.eigenvalue n + |A| at hsigma
    linarith
  rcases finite_nonzero_uniform_gap
      (unitIntervalLinearizedGrowth p uStar vStar) hstable N with
    ⟨finiteRate, hfiniteRate, hfinite⟩
  let rate : ℝ := min finiteRate 1
  have hrate : 0 < rate := lt_min hfiniteRate one_pos
  refine ⟨rate, hrate, hrate, ?_⟩
  intro n hn0
  by_cases hnN : n < N
  · have hmode := hfinite n hnN hn0
    have hrle : rate ≤ finiteRate := min_le_left _ _
    linarith
  · have hmode := htail n (Nat.le_of_not_gt hnN)
    have hrle : rate ≤ 1 := min_le_right _ _
    linarith
end
end Chemotaxis.Paper3
end

section
open MeasureTheory Set
open scoped Topology Interval
namespace Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalDomain
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Genuine spatial Neumann integration by parts** discharging the `hIBP`
frontier.  Given the `C²`-up-to-boundary regularity of the lifted interval
functions (right-derivatives in the interior, continuity of `lift test` and of
`deriv (lift f)` on `[0,1]`, interval-integrable derivatives) and the boundary
identification of `deriv (lift f)` at the endpoints with the genuine one-sided
`intervalDomainNormalDeriv`, the spatial integration-by-parts identity holds:

  `∫₀¹ test·Δf = intervalDomainNeumannBoundaryTerm test f − ∫₀¹ test'·f'`. -/
theorem intervalDomain_spatial_integrationByParts_identity
    (test f : intervalDomain.Point → ℝ)
    (htest_cont : ContinuousOn (intervalDomainLift test) (Set.Icc 0 1))
    (hf1_cont : ContinuousOn (deriv (intervalDomainLift f)) (Set.Icc 0 1))
    (htest_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (intervalDomainLift test)
        (deriv (intervalDomainLift test) x) (Set.Ioi x) x)
    (hf_deriv2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (deriv (intervalDomainLift f))
        (deriv (deriv (intervalDomainLift f)) x) (Set.Ioi x) x)
    (htest1_int :
      IntervalIntegrable (deriv (intervalDomainLift test)) volume 0 1)
    (hf2_int :
      IntervalIntegrable (deriv (deriv (intervalDomainLift f))) volume 0 1)
    (hbdryR :
      deriv (intervalDomainLift f) 1 =
        intervalDomain.normalDeriv f intervalDomainRightEndpoint)
    (hbdryL :
      deriv (intervalDomainLift f) 0 =
        intervalDomain.normalDeriv f intervalDomainLeftEndpoint) :
    intervalDomain.integral (fun x => test x * intervalDomain.laplacian f x) =
      intervalDomainNeumannBoundaryTerm test f -
        intervalDomainDerivativePairIntegral test f := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le h01
  -- Mathlib integration by parts (right-derivative form).
  have hIBP :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
      (u := intervalDomainLift test) (v := deriv (intervalDomainLift f))
      (u' := deriv (intervalDomainLift test))
      (v' := deriv (deriv (intervalDomainLift f)))
      (a := 0) (b := 1)
      (by rw [huIcc]; exact htest_cont)
      (by rw [huIcc]; exact hf1_cont)
      (by rw [min_eq_left h01, max_eq_right h01]; exact htest_deriv)
      (by rw [min_eq_left h01, max_eq_right h01]; exact hf_deriv2)
      htest1_int hf2_int
  -- LHS bridge: the domain integral of `test·Δf` is the parametric integral.
  have hLHS :
      intervalDomain.integral (fun x => test x * intervalDomain.laplacian f x) =
        ∫ y in (0 : ℝ)..1,
          intervalDomainLift test y * deriv (deriv (intervalDomainLift f)) y := by
    change intervalDomainIntegral (fun x => test x * intervalDomainLaplacian f x) = _
    unfold intervalDomainIntegral
    refine intervalIntegral.integral_congr ?_
    intro y hy
    have hy' : y ∈ Set.Icc (0 : ℝ) 1 := huIcc ▸ hy
    simp only [intervalDomainLift, intervalDomainLaplacian, dif_pos hy']
  -- Boundary bridge: the IBP boundary term is `intervalDomainNeumannBoundaryTerm`.
  have e1 : intervalDomainLift test 1 = test intervalDomainRightEndpoint := by
    simp only [intervalDomainLift,
      dif_pos (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩)]
    rfl
  have e0 : intervalDomainLift test 0 = test intervalDomainLeftEndpoint := by
    simp only [intervalDomainLift,
      dif_pos (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩)]
    rfl
  have hbdry :
      intervalDomainLift test 1 * deriv (intervalDomainLift f) 1 -
          intervalDomainLift test 0 * deriv (intervalDomainLift f) 0 =
        intervalDomainNeumannBoundaryTerm test f := by
    unfold intervalDomainNeumannBoundaryTerm
    rw [hbdryR, hbdryL, e1, e0]
  -- Pair bridge: the remaining integral is the derivative-pair dissipation.
  have hPair :
      (∫ x in (0 : ℝ)..1,
          deriv (intervalDomainLift test) x * deriv (intervalDomainLift f) x) =
        intervalDomainDerivativePairIntegral test f := rfl
  rw [hLHS, hIBP, hbdry, hPair]
end Chemotaxis.Paper2.IntervalDomainEnergyStep
end

section
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Rewrite a subtype power integral as the corresponding lift power integral. -/
theorem intervalDomain_integral_rpow_eq_lift_integral
    {q : ℝ} {f : intervalDomain.Point → ℝ} :
    intervalDomain.integral (fun x => f x ^ q) =
      ∫ y in (0 : ℝ)..1, (intervalDomainLift f y) ^ q := by
  change (∫ y in (0 : ℝ)..1,
      intervalDomainLift (fun x : intervalDomain.Point => f x ^ q) y) =
    ∫ y in (0 : ℝ)..1, (intervalDomainLift f y) ^ q
  refine intervalIntegral.integral_congr ?_
  intro y hy
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hy
  simp [intervalDomainLift, hyIcc]
end Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalFullKernelRegularity
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The lift of a pointwise product is the product of the lifts (everywhere on
`ℝ`). -/
theorem intervalDomainLift_mul (f g : intervalDomain.Point → ℝ) (y : ℝ) :
    intervalDomainLift (fun x => f x * g x) y
      = intervalDomainLift f y * intervalDomainLift g y := by
  unfold intervalDomainLift
  by_cases hy : y ∈ Set.Icc (0 : ℝ) 1 <;> simp [hy]
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A jointly-continuous space-time field on the open-time/closed-space slab,
restricted to a fixed interior time, is continuous in space on `[0,1]`. -/
theorem intervalDomain_continuousOn_timeSlice
    {g : ℝ → ℝ → ℝ} {T t : ℝ}
    (hg : ContinuousOn (Function.uncurry g)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1))
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ContinuousOn (fun x => g t x) (Set.Icc (0 : ℝ) 1) := by
  have hmap : ContinuousOn (fun x : ℝ => (t, x)) (Set.Icc (0 : ℝ) 1) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hsub : Set.MapsTo (fun x : ℝ => (t, x)) (Set.Icc (0 : ℝ) 1)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    fun x hx => Set.mk_mem_prod ht hx
  exact hg.comp hmap hsub
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A closed time-slab `[t−δ,t+δ] ⊆ (0,T)` together with the open ball, for a
positive radius `δ`. -/
theorem exists_closedSlab_subset
    {t T : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball t δ ⊆ Set.Ioo (0 : ℝ) T ∧
      Set.Icc (t - δ) (t + δ) ⊆ Set.Ioo (0 : ℝ) T := by
  obtain ⟨δ', hδ'pos, hsub'⟩ := exists_ball_subset_Ioo ht
  refine ⟨δ' / 2, by positivity, ?_, ?_⟩
  · exact subset_trans (Metric.ball_subset_ball (by linarith)) hsub'
  · intro x hx
    apply hsub'
    rw [Metric.mem_ball, Real.dist_eq]
    rw [Set.mem_Icc] at hx
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2]
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory intervalIntegral
open Chemotaxis.IntervalDomain Chemotaxis.CosineSpectrum
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalCosineCoeffDecay Chemotaxis.IntervalCosineInversion
open Chemotaxis.HeatKernelGradientEstimates Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.PDE.ResolventEstimate Chemotaxis.CosineParsevalTransfer
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.Paper3 (unitIntervalNeumannSpectrum)
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2 (IsPaper2ClassicalSolution)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Range boundedness of `|u t ·|` for a classical solution at an interior time.**

For an `IsPaper2ClassicalSolution` and every interior time `t ∈ (0,T)`, the
absolute-value range `{|u t x| : x : intervalDomainPoint}` is bounded above.

Proof: conjunct (7) of `intervalDomainClassicalRegularity` provides
`ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc 0 1)`, hence
`ContinuousOn (intervalDomainLift (u t)) (Icc 0 1)`; composing with `|·|`
gives a continuous function on the compact `Icc 0 1`, whose image is bounded
above.  For every `x : intervalDomainPoint`, `intervalDomainLift (u t) x.1 =
u t x` (since `x.1 ∈ Icc 0 1`), so the absolute-value range over the subtype
embeds into the absolute-value image over `Icc 0 1`, which is bounded.

This is the internal discharge for the `hrangeBounded` data hypothesis of the
`no_hreach` umbrella in `IntervalDomainTheorem11Umbrella.lean`. -/
theorem classicalSolution_u_range_bddAbove
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    BddAbove (Set.range (fun x : intervalDomainPoint => |u t x|)) := by
  classical
  -- conjunct (7): closed-domain `C²` regularity of the lift on `Icc 0 1`.
  have hcont : ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0:ℝ) 1) :=
    ((hsol.regularity.2.2.2.2.1 t ht).1.1).continuousOn
  -- image of `|lift (u t)|` over the compact `Icc 0 1` is bounded above.
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc.image_of_continuousOn hcont.abs).bddAbove
  refine ⟨B, ?_⟩
  rintro _ ⟨x, rfl⟩
  -- bound at `x.1 ∈ Icc 0 1`.
  have hBx : |intervalDomainLift (u t) x.1| ≤ B := hB ⟨x.1, x.2, rfl⟩
  -- `intervalDomainLift (u t) x.1 = u t x`.
  have hlift : intervalDomainLift (u t) x.1 = u t x :=
    intervalDomainLift_coe_apply _ _
  simpa only [hlift] using hBx
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainLpEnergy_eq_powerEnergy_of_pos
    {q t : ℝ} {u : ℝ → intervalDomain.Point → ℝ}
    (hpos : ∀ x : intervalDomain.Point, 0 < u t x) :
    intervalDomainLpEnergy q u t = intervalDomainPowerEnergy q u t := by
  unfold intervalDomainLpEnergy intervalDomainPowerEnergy
  change intervalDomainIntegral (fun x => |u t x| ^ q) = _
  unfold intervalDomainIntegral
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le (zero_le_one)] at hy
  simp [intervalDomainLift, hy, abs_of_pos (hpos ⟨y, hy⟩)]
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open MeasureTheory intervalIntegral
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalResolverGradientTransfer
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2 (IsPaper2ClassicalSolution)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Continuity of `deriv (lift (u τ))` on the CLOSED `[0,1]`** for a classical
solution.  Interior continuity is from `C²` (conjunct from `.2.2.1`); endpoint
continuity (within `[0,1]`) is the genuine one-sided Neumann limit
`deriv(lift u) → 0` (conjunct 6) glued with the recorded endpoint value
`deriv(lift u) e = 0` (conjunct 7) — both sides agree with the value `0`. -/
theorem solution_deriv_lift_continuousOn_Icc
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    ContinuousOn (deriv (intervalDomainLift (u τ))) (Set.Icc (0:ℝ) 1) := by
  classical
  have hC1 : ContDiffOn ℝ 2 (intervalDomainLift (u τ)) (Set.Ioo (0:ℝ) 1) :=
    (hsol.regularity.1 τ hτ).1
  have h6 := (hsol.regularity.2.2.2.1 τ hτ).1
  obtain ⟨htend0, htend1⟩ := h6
  have hbc0 : deriv (intervalDomainLift (u τ)) 0 = 0 :=
    (hsol.regularity.2.2.2.2.1 τ hτ).1.2.1
  have hbc1 : deriv (intervalDomainLift (u τ)) 1 = 0 :=
    (hsol.regularity.2.2.2.2.1 τ hτ).1.2.2
  -- interior continuity of `deriv` (C² ⇒ `deriv` continuous on the open interior).
  have hint : ContinuousOn (deriv (intervalDomainLift (u τ))) (Set.Ioo (0:ℝ) 1) :=
    hC1.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  -- now glue continuity at the endpoints.
  intro e he
  rcases eq_or_lt_of_le he.1 with he0 | he0
  · -- e = 0.
    subst he0
    rw [ContinuousWithinAt]
    rw [hbc0, nhdsWithin_Icc_eq_nhdsGE (by norm_num : (0:ℝ) < 1)]
    -- `𝓝[≥] 0 = 𝓝[>] 0 ⊔ pure 0`; tendsto along each.
    have hsplit : 𝓝[Set.Ici (0:ℝ)] 0 = 𝓝[Set.Ioi (0:ℝ)] 0 ⊔ 𝓝[{(0:ℝ)}] 0 := by
      rw [← nhdsWithin_union, Set.Ioi_union_left]
    rw [hsplit, Filter.tendsto_sup]
    refine ⟨htend0, ?_⟩
    rw [nhdsWithin_singleton]
    have := tendsto_pure_nhds (deriv (intervalDomainLift (u τ))) (0:ℝ)
    rwa [hbc0] at this
  · rcases eq_or_lt_of_le he.2 with he1 | he1
    · -- e = 1.
      subst he1
      rw [ContinuousWithinAt]
      rw [hbc1, nhdsWithin_Icc_eq_nhdsLE (by norm_num : (0:ℝ) < 1)]
      have hsplit : 𝓝[Set.Iic (1:ℝ)] 1 = 𝓝[Set.Iio (1:ℝ)] 1 ⊔ 𝓝[{(1:ℝ)}] 1 := by
        rw [← nhdsWithin_union, Set.Iio_union_right]
      rw [hsplit, Filter.tendsto_sup]
      refine ⟨htend1, ?_⟩
      rw [nhdsWithin_singleton]
      have := tendsto_pure_nhds (deriv (intervalDomainLift (u τ))) (1:ℝ)
      rwa [hbc1] at this
    · -- interior.
      have hcw : ContinuousWithinAt (deriv (intervalDomainLift (u τ))) (Set.Ioo (0:ℝ) 1) e :=
        hint e ⟨he0, he1⟩
      exact hcw.mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (IsOpen.mem_nhds isOpen_Ioo ⟨he0, he1⟩))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Interior `HasDerivAt` of the lift of a `u`-difference (and of its derivative
field) for a classical solution, with the second derivative the abstract Laplacian.
The genuine input is the `C²` interior regularity (`.2.2.1`). -/
theorem lift_hasDerivAt_interior
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (intervalDomainLift (u τ)) (deriv (intervalDomainLift (u τ)) x) x
      ∧ HasDerivAt (deriv (intervalDomainLift (u τ)))
          (deriv (fun z => deriv (intervalDomainLift (u τ)) z) x) x := by
  have hC1 : ContDiffOn ℝ 2 (intervalDomainLift (u τ)) (Set.Ioo (0:ℝ) 1) :=
    (hsol.regularity.1 τ hτ).1
  have hd1 : DifferentiableAt ℝ (intervalDomainLift (u τ)) x :=
    (hC1.differentiableOn (by norm_num)).differentiableAt (IsOpen.mem_nhds isOpen_Ioo hx)
  have hC1d : ContDiffOn ℝ 1 (deriv (intervalDomainLift (u τ))) (Set.Ioo (0:ℝ) 1) :=
    hC1.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hd2 : DifferentiableAt ℝ (deriv (intervalDomainLift (u τ))) x :=
    (hC1d.differentiableOn (by norm_num)).differentiableAt (IsOpen.mem_nhds isOpen_Ioo hx)
  exact ⟨hd1.hasDerivAt, hd2.hasDerivAt⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Open-interior flux integration-by-parts** (the chemotaxis cousin of
`intervalEnergyByParts_open`).  Requires only continuity of `φ, F` on `[0,1]`,
interior `HasDerivAt`, integrability, and the flux endpoint vanishing
`F 0 = F 1 = 0`.  `∫₀¹ φ·F' = − ∫₀¹ φ'·F`. -/
theorem intervalFluxByParts_open
    {φ φ' F F' : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.uIcc (0 : ℝ) 1))
    (hF_cont : ContinuousOn F (Set.uIcc (0 : ℝ) 1))
    (hφ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ' x) x)
    (hF : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' x) x)
    (hφ'int : IntervalIntegrable φ' MeasureTheory.volume 0 1)
    (hF'int : IntervalIntegrable F' MeasureTheory.volume 0 1)
    (hbc0 : F 0 = 0) (hbc1 : F 1 = 0) :
    (∫ x in (0 : ℝ)..1, φ x * F' x) = - ∫ x in (0 : ℝ)..1, φ' x * F x := by
  classical
  have hmm : Set.Ioo (min (0:ℝ) 1) (max 0 1) = Set.Ioo (0:ℝ) 1 := by
    rw [min_eq_left (by norm_num : (0:ℝ) ≤ 1), max_eq_right (by norm_num : (0:ℝ) ≤ 1)]
  have hφ_io : ∀ x ∈ Set.Ioo (min (0:ℝ) 1) (max 0 1), HasDerivAt φ (φ' x) x := by
    rw [hmm]; exact hφ
  have hF_io : ∀ x ∈ Set.Ioo (min (0:ℝ) 1) (max 0 1), HasDerivAt F (F' x) x := by
    rw [hmm]; exact hF
  have hIBP :
      (∫ x in (0:ℝ)..1, φ x * F' x) =
        φ 1 * F 1 - φ 0 * F 0 - ∫ x in (0:ℝ)..1, φ' x * F x :=
    integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hφ_cont hF_cont hφ_io hF_io hφ'int hF'int
  rw [hIBP, hbc0, hbc1]; ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Interval-integrability of `deriv (deriv (lift (u τ)))` over `[0,1]` (closed-`Icc`
`C²` ⇒ `derivWithin²` continuous; `deriv² = derivWithin²` on the interior). -/
theorem solution_lap_lift_intervalIntegrable
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    IntervalIntegrable
      (fun y => deriv (fun z => deriv (intervalDomainLift (u τ)) z) y) volume 0 1 := by
  classical
  have hCc : ContDiffOn ℝ 2 (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 τ hτ).1.1
  have hCo : ContDiffOn ℝ 2 (intervalDomainLift (u τ)) (Set.Ioo (0:ℝ) 1) :=
    (hsol.regularity.1 τ hτ).1
  have huniq : UniqueDiffOn ℝ (Set.Icc (0:ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  set ddIcc : ℝ → ℝ := derivWithin (derivWithin (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1))
    (Set.Icc (0:ℝ) 1) with hddIcc
  have hd1 : ContDiffOn ℝ 1 (derivWithin (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1))
      (Set.Icc (0:ℝ) 1) := hCc.derivWithin huniq (by norm_num)
  have hddIccCont : ContinuousOn ddIcc (Set.Icc (0:ℝ) 1) :=
    hd1.continuousOn_derivWithin huniq (by norm_num)
  have hddIccInt : IntervalIntegrable ddIcc volume 0 1 := by
    have : ContinuousOn ddIcc (Set.uIcc (0:ℝ) 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]; exact hddIccCont
    exact this.intervalIntegrable
  have heq : Set.EqOn (fun y => deriv (fun z => deriv (intervalDomainLift (u τ)) z) y)
      ddIcc (Set.Ioo (0:ℝ) 1) := by
    intro y hy
    have hinner : ∀ z ∈ Set.Ioo (0:ℝ) 1,
        deriv (intervalDomainLift (u τ)) z
          = derivWithin (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1) z := by
      intro z hz
      have hd : DifferentiableAt ℝ (intervalDomainLift (u τ)) z :=
        (hCo.differentiableOn (by norm_num)).differentiableAt (IsOpen.mem_nhds isOpen_Ioo hz)
      rw [hd.derivWithin (huniq.uniqueDiffWithinAt (Set.Ioo_subset_Icc_self hz))]
    have hO : deriv (fun z => deriv (intervalDomainLift (u τ)) z) y
        = deriv (derivWithin (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1)) y := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo hy] with z hz using hinner z hz
    have hdd : DifferentiableAt ℝ (derivWithin (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1)) y :=
      (hd1.differentiableOn (by norm_num)).differentiableAt
        (mem_nhds_iff.2 ⟨Set.Ioo (0:ℝ) 1, Set.Ioo_subset_Icc_self, isOpen_Ioo, hy⟩)
    change deriv (fun z => deriv (intervalDomainLift (u τ)) z) y = ddIcc y
    rw [hO, hddIcc, hdd.derivWithin (huniq.uniqueDiffWithinAt (Set.Ioo_subset_Icc_self hy))]
  refine hddIccInt.congr_ae ?_
  rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
  have hnull : volume ({(1:ℝ)} : Set ℝ) = 0 := Real.volume_singleton
  refine (MeasureTheory.ae_iff).2 (measure_mono_null ?_ hnull)
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy
  push Not at hy
  obtain ⟨hyIoc, hne⟩ := hy
  simp only [Set.mem_singleton_iff]
  by_contra hy1
  exact hne ((heq ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hy1⟩).symm)
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem timeDeriv_isGenuine
    {p : CM2Params} {T : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {x : intervalDomain.Point} (_hx : (x.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun s : ℝ => u s x) (intervalDomain.timeDeriv u t x) t := by
  have hreg : intervalDomainClassicalRegularity T u v := hsol.regularity
  have hdiff : DifferentiableAt ℝ (fun s : ℝ => u s x) t :=
    (hreg.2.1 x t ht).1.1
  simpa [intervalDomain, intervalDomainClassicalRegularity] using hdiff.hasDerivAt
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem power_hasDerivAt_interior
    {p : CM2Params} {T q : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun r => (intervalDomainLift (u r) y) ^ q)
      (intervalDomainPowerDeriv q u s y) s := by
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hy
  set x : intervalDomain.Point := ⟨y, hyIcc⟩ with hx
  have hlift : ∀ r : ℝ, intervalDomainLift (u r) y = u r x := by
    intro r
    simp [intervalDomainLift, hyIcc, hx]
  have hslice := timeDeriv_isGenuine hsol (x := x) hy hs
  have hpow := hslice.rpow_const (p := q)
    (Or.inl (ne_of_gt (_root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol hs.1 hs.2 x)))
  have hfun : (fun r : ℝ => (intervalDomainLift (u r) y) ^ q) =
      fun r : ℝ => (u r x) ^ q := by
    funext r
    rw [hlift r]
  rw [hfun]
  unfold intervalDomainPowerDeriv
  rw [hlift s, show (fun r : ℝ => intervalDomainLift (u r) y) =
      (fun r : ℝ => u r x) from funext hlift]
  refine hpow.congr_deriv ?_
  change deriv (fun r : ℝ => u r x) s * q * u s x ^ (q - 1) =
    q * u s x ^ (q - 1) * deriv (fun r : ℝ => u r x) s
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem powerDeriv_continuousOn
    {p : CM2Params} {T q : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v) :
    ContinuousOn (Function.uncurry (intervalDomainPowerDeriv q u))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hU := hsol.regularity.2.2.2.2.2.2.1
  have hUt := hsol.regularity.2.2.2.2.2.1.1
  have hne : ∀ z ∈ Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u z.1) z.2 ≠ 0 := by
    intro z hz
    rcases Set.mem_prod.mp hz with ⟨ht, hx⟩
    let x : intervalDomain.Point := ⟨z.2, hx⟩
    have hpos : 0 < u z.1 x := _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht.1 ht.2 x
    exact ne_of_gt (by simpa [intervalDomainLift, hx] using hpos)
  have hpow := hU.rpow_const (p := q - 1) (fun z hz => Or.inl (hne z hz))
  have hconst : ContinuousOn (fun _ : ℝ × ℝ => q)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := continuousOn_const
  have hprod := hconst.mul (hpow.mul hUt)
  refine hprod.congr ?_
  intro z hz
  simp [intervalDomainPowerDeriv, Function.uncurry]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem power_continuousOn_timeSlice
    {p : CM2Params} {T q t : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ContinuousOn (fun y => (intervalDomainLift (u t) y) ^ q)
      (Set.Icc (0 : ℝ) 1) := by
  have hU := intervalDomain_continuousOn_timeSlice
    hsol.regularity.2.2.2.2.2.2.1 ht
  exact hU.rpow_const (fun y hy => Or.inl (ne_of_gt (by
    let x : intervalDomain.Point := ⟨y, hy⟩
    have hpos : 0 < u t x := _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht.1 ht.2 x
    simpa [intervalDomainLift, hy] using hpos)))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem powerEnergy_hasDerivAt
    {p : CM2Params} {T q : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun s => intervalDomainPowerEnergy q u s)
      (∫ y in (0 : ℝ)..1, intervalDomainPowerDeriv q u t y) t := by
  obtain ⟨δ, hδ, hball, hIcc⟩ := exists_closedSlab_subset ht
  have hjoint := powerDeriv_continuousOn (q := q) hsol
  have hslab := hjoint.mono (Set.prod_mono hIcc (le_refl _))
  have hslice := intervalDomain_continuousOn_timeSlice hjoint ht
  have hF'_meas : AEStronglyMeasurable
      (intervalDomainPowerDeriv q u t) intervalDomainInteriorMeasure :=
    (hslice.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hF_int : IntervalIntegrable
      (fun y => (intervalDomainLift (u t) y) ^ q) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact power_continuousOn_timeSlice (q := q) hsol ht
  have hF_meas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun y => (intervalDomainLift (u s) y) ^ q)
        intervalDomainInteriorMeasure := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact ((power_continuousOn_timeSlice (q := q) hsol hs).mono
      Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  obtain ⟨bound, hbound_int, h_bound⟩ :=
    exists_bound_of_continuousOn_slab hδ hslab
  have h_diff : ∀ᵐ y ∂intervalDomainInteriorMeasure,
      ∀ s ∈ Metric.ball t δ,
        HasDerivAt (fun r => (intervalDomainLift (u r) y) ^ q)
          (intervalDomainPowerDeriv q u s y) s := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
    exact Filter.Eventually.of_forall (fun y hy s hs =>
      power_hasDerivAt_interior hsol hy (hball hs))
  exact intervalIntegral_hasDerivAt_time_of_local hδ hF_meas hF_int
    hF'_meas h_bound hbound_int h_diff
end
end Chemotaxis.Paper2.IntervalDomainM
end

section
open MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open Chemotaxis.IntervalFullKernelRegularity
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Continuity of `deriv (lift f)` on the closed `[0,1]` from closed-`C²` and the
genuine endpoint Neumann values `derivWithin (lift f) [0,1] {0,1} = 0`. -/
theorem deriv_intervalDomainLift_continuousOn_Icc_of_regularity
    {f : intervalDomainPoint → ℝ}
    (hf : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1))
    (hdw0 : derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) 0 = 0)
    (hdw1 : derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) 1 = 0) :
    ContinuousOn (deriv (intervalDomainLift f)) (Set.Icc (0:ℝ) 1) := by
  refine (continuousOn_derivWithin_of_contDiffOn_two hf).congr ?_
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · rw [← hx0, deriv_intervalDomainLift_eq_zero_at_zero, hdw0]
  · rcases eq_or_lt_of_le hx.2 with hx1 | hx1
    · rw [hx1, deriv_intervalDomainLift_eq_zero_at_one, hdw1]
    · exact deriv_eq_derivWithin_interior ⟨hx0, hx1⟩
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open MeasureTheory intervalIntegral
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalResolverGradientTransfer
open scoped Topology BigOperators
namespace Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Single-slice pointwise lift bound by the sup-norm.**  For a classical solution
`u` at an interior time `τ`, `|lift (u τ) y| ≤ supNorm (u τ)` for every `y ∈ [0,1]`:
the lift is continuous on the compact `[0,1]`, so its range of absolute values is
`BddAbove` and the `sSup` defining `supNorm` is a genuine upper bound. -/
theorem abs_lift_le_supNorm
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |intervalDomainLift (u τ) y| ≤ intervalDomainSupNorm (u τ) := by
  classical
  have hcont : ContinuousOn (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1) :=
    _root_.Chemotaxis.Paper2.solution_lift_continuousOn_Icc hsol hτ
  have hbdd : BddAbove
      (Set.range (fun x : intervalDomainPoint => |u τ x|)) := by
    have hcompact : IsCompact (Set.Icc (0:ℝ) 1) := isCompact_Icc
    obtain ⟨B, hB⟩ := (hcompact.image_of_continuousOn (hcont.abs)).bddAbove
    refine ⟨B, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hBx := hB ⟨x.1, x.2, rfl⟩
    have hlift : intervalDomainLift (u τ) x.1 = u τ x :=
      intervalDomainLift_coe_apply (u τ) x
    simpa only [hlift] using hBx
  have hle : |u τ ⟨y, hy⟩| ≤ intervalDomainSupNorm (u τ) :=
    le_csSup hbdd ⟨⟨y, hy⟩, rfl⟩
  have hlift : intervalDomainLift (u τ) y = u τ ⟨y, hy⟩ := by
    simp [intervalDomainLift, hy]
  rw [hlift]; exact hle
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalFullKernelRegularity
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainLift_laplacian_intervalIntegrable_of_contDiffOn
    {f : intervalDomain.Point → ℝ}
    (hf : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1)) :
    IntervalIntegrable
      (intervalDomainLift (fun x => intervalDomain.laplacian f x))
      volume 0 1 := by
  have hderiv2 :
      IntervalIntegrable (deriv (deriv (intervalDomainLift f))) volume 0 1 :=
    intervalIntegrable_deriv_deriv_of_contDiffOn_two hf
  refine hderiv2.congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  have hne1 : ∀ᵐ y ∂volume, y ≠ (1 : ℝ) := by
    have heq : {y : ℝ | ¬ y ≠ 1} = {(1 : ℝ)} := by
      ext y
      simp
    rw [ae_iff, heq]
    exact Real.volume_singleton
  filter_upwards [hne1] with y hyne hymem
  rw [Set.uIoc_of_le zero_le_one] at hymem
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hymem.1, lt_of_le_of_ne hymem.2 hyne⟩
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hyIoo
  simp only [intervalDomainLift, hyIcc, dif_pos]
  change deriv (fun y => deriv (intervalDomainLift f) y) y =
    intervalDomainLaplacian f ⟨y, hyIcc⟩
  rfl
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomain_integral_abs_sub_le_supNorm
    (f g : intervalDomain.Point → ℝ)
    (hf : IntervalIntegrable (intervalDomainLift f) volume 0 1)
    (hg : IntervalIntegrable (intervalDomainLift g) volume 0 1)
    (hbdd : BddAbove (Set.range (fun x : intervalDomain.Point => |f x - g x|))) :
    |intervalDomain.integral f - intervalDomain.integral g| ≤
      intervalDomain.supNorm (fun x => f x - g x) := by
  classical
  change |intervalDomainIntegral f - intervalDomainIntegral g| ≤
    intervalDomainSupNorm (fun x => f x - g x)
  have hsub :
      intervalDomainIntegral f - intervalDomainIntegral g =
        ∫ y in (0 : ℝ)..1, (intervalDomainLift f y - intervalDomainLift g y) := by
    unfold intervalDomainIntegral
    rw [intervalIntegral.integral_sub hf hg]
  rw [hsub]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1)
    (C := intervalDomainSupNorm (fun x => f x - g x))
    (f := fun y => intervalDomainLift f y - intervalDomainLift g y) (by
      intro y hyu
      rw [Set.uIoc_of_le (zero_le_one)] at hyu
      have hy : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hyu.1, hyu.2⟩
      have hle :
          |f ⟨y, hy⟩ - g ⟨y, hy⟩| ≤
            intervalDomainSupNorm (fun x => f x - g x) := by
        unfold intervalDomainSupNorm
        exact le_csSup hbdd ⟨⟨y, hy⟩, rfl⟩
      simpa [intervalDomainLift, hy, Real.norm_eq_abs] using hle)
  simpa using hnorm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalDomain_solution_lift_continuousOn_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
  ((hsol.regularity.2.2.2.2.1 t ht).1.1).continuousOn
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalDomain_solution_slice_abs_bddAbove
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    BddAbove (Set.range (fun x : intervalDomain.Point => |u t x|)) := by
  classical
  have hcont := intervalDomain_solution_lift_continuousOn_Icc hsol ht
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc.image_of_continuousOn hcont.abs).bddAbove
  refine ⟨M, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hx := hM ⟨x.1, x.2, rfl⟩
  have hlift : intervalDomainLift (u t) x.1 = u t x :=
    intervalDomainLift_coe_apply (u t) x
  simpa [hlift] using hx
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On the unit interval, the mass of a positive classical slice is bounded by
its concrete supremum norm. -/
theorem intervalDomain_classicalSolution_mass_le_supNorm
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    intervalDomain.integral (u t) ≤ intervalDomain.supNorm (u t) := by
  have hu_cont := intervalDomain_solution_lift_continuousOn_Icc hsol ht
  have hu_int : IntervalIntegrable (intervalDomainLift (u t)) volume 0 1 := by
    have hu_cont_uIcc : ContinuousOn (intervalDomainLift (u t))
        (Set.uIcc (0 : ℝ) 1) := by
      simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hu_cont
    exact hu_cont_uIcc.intervalIntegrable
  have hzero_int : IntervalIntegrable
      (intervalDomainLift (fun _ : intervalDomain.Point => (0 : ℝ))) volume 0 1 := by
    have hzero : intervalDomainLift (fun _ : intervalDomain.Point => (0 : ℝ)) =
        fun _ => 0 := by
      funext y
      simp [intervalDomainLift]
    rw [hzero]
    exact intervalIntegrable_const
  have hbdd := intervalDomain_solution_slice_abs_bddAbove hsol ht
  have hbdd_diff :
      BddAbove (Set.range (fun x : intervalDomain.Point => |u t x - 0|)) := by
    simpa using hbdd
  have hle := intervalDomain_integral_abs_sub_le_supNorm
    (f := u t) (g := fun _ => 0) hu_int hzero_int hbdd_diff
  have hzero_mass :
      intervalDomain.integral (fun _ : intervalDomain.Point => (0 : ℝ)) = 0 := by
    change intervalDomainIntegral (fun _ : intervalDomain.Point => (0 : ℝ)) = 0
    unfold intervalDomainIntegral
    have hzero : intervalDomainLift (fun _ : intervalDomain.Point => (0 : ℝ)) =
        fun _ => 0 := by
      funext y
      simp [intervalDomainLift]
    rw [hzero]
    simp
  rw [hzero_mass] at hle
  have habs :
      |intervalDomain.integral (u t)| ≤ intervalDomain.supNorm (u t) := by
    simpa using hle
  exact (le_abs_self _).trans habs
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalFullKernelRegularity
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem diffusionTest_lift_eq_on_Icc
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    Set.EqOn
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (fun y => (intervalDomainLift (u t) y) ^ (pExp - 2) *
        intervalDomainLift (u t) y)
      (Set.Icc (0 : ℝ) 1) := by
  intro y hy
  have hpos : 0 < u t (⟨y, hy⟩ : intervalDomain.Point) :=
    _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht0 htT ⟨y, hy⟩
  simp [intervalDomainLift, intervalDomainLpDiffusionTest, hy, abs_of_pos hpos]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem diffusionTest_contDiffOn_two
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ContDiffOn ℝ 2
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (Set.Icc (0 : ℝ) 1) := by
  have hCu : ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc 0 1) :=
    (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1
  have hne : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u t) y ≠ 0 :=
    fun y hy => ne_of_gt (lift_u_pos_Icc hsol ht0 htT y hy)
  have hpow : ContDiffOn ℝ 2
      (fun y => (intervalDomainLift (u t) y) ^ (pExp - 2)) (Set.Icc 0 1) :=
    hCu.rpow_const_of_ne hne
  exact (hpow.mul hCu).congr (diffusionTest_lift_eq_on_Icc hsol ht0 htT)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem lift_lp_diffusion_intervalIntegrable
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable
      (intervalDomainLift (fun x =>
        intervalDomainLpDiffusionTest pExp u t x *
          intervalDomain.laplacian (u t) x)) volume 0 1 := by
  have hCu : ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc 0 1) :=
    (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1
  have htest : ContinuousOn
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (diffusionTest_contDiffOn_two hsol ht0 htT).continuousOn
  have hlap := intervalDomainLift_laplacian_intervalIntegrable_of_contDiffOn hCu
  rw [show intervalDomainLift (fun x =>
      intervalDomainLpDiffusionTest pExp u t x *
        intervalDomain.laplacian (u t) x) =
      fun y => intervalDomainLift (intervalDomainLpDiffusionTest pExp u t) y *
        intervalDomainLift (fun x => intervalDomain.laplacian (u t) x) y by
    funext y
    exact intervalDomainLift_mul _ _ y]
  exact hlap.continuousOn_mul htest
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem lift_chemDivM_intervalIntegrable
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable
      (intervalDomainLift (intervalDomainChemotaxisDivM p (u t) (v t)))
      volume 0 1 := by
  have hderiv := deriv_fluxM_intervalIntegrable hsol ht0 htT
  refine hderiv.congr_ae ?_
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
  exact Filter.Eventually.of_forall fun y hy => by
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hy.1, hy.2⟩
    simp only [intervalDomainLift, hyIcc, dif_pos]
    rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem lift_lp_chemotaxisM_intervalIntegrable
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable
      (intervalDomainLift (fun x =>
        intervalDomainLpDiffusionTest pExp u t x *
          intervalDomainChemotaxisDivM p (u t) (v t) x)) volume 0 1 := by
  have htest : ContinuousOn
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (diffusionTest_contDiffOn_two hsol ht0 htT).continuousOn
  have hchem := lift_chemDivM_intervalIntegrable hsol ht0 htT
  rw [show intervalDomainLift (fun x =>
      intervalDomainLpDiffusionTest pExp u t x *
        intervalDomainChemotaxisDivM p (u t) (v t) x) =
      fun y => intervalDomainLift (intervalDomainLpDiffusionTest pExp u t) y *
        intervalDomainLift (intervalDomainChemotaxisDivM p (u t) (v t)) y by
    funext y
    exact intervalDomainLift_mul _ _ y]
  exact hchem.continuousOn_mul htest
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem lift_reaction_continuousOn
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ContinuousOn
      (intervalDomainLift (fun x =>
        u t x * (p.a - p.b * (u t x) ^ p.α)))
      (Set.uIcc (0 : ℝ) 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  have hCu : ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc 0 1) :=
    (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1
  have hne : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u t) y ≠ 0 :=
    fun y hy => ne_of_gt (lift_u_pos_Icc hsol ht0 htT y hy)
  have hpow := hCu.continuousOn.rpow_const
    (p := p.α) (fun y hy => Or.inl (hne y hy))
  have hca : ContinuousOn (fun _ : ℝ => p.a) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const
  have hcb : ContinuousOn (fun _ : ℝ => p.b) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const
  have hcomp : ContinuousOn
      (fun y => intervalDomainLift (u t) y *
        (p.a - p.b * (intervalDomainLift (u t) y) ^ p.α))
      (Set.Icc (0 : ℝ) 1) :=
    hCu.continuousOn.mul (hca.sub (hcb.mul hpow))
  refine hcomp.congr ?_
  intro y hy
  simp [intervalDomainLift, hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem lift_lp_logistic_intervalIntegrable
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable
      (intervalDomainLift (fun x =>
        intervalDomainLpDiffusionTest pExp u t x *
          (u t x * (p.a - p.b * (u t x) ^ p.α)))) volume 0 1 := by
  have htest : ContinuousOn
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (diffusionTest_contDiffOn_two hsol ht0 htT).continuousOn
  have hreact : IntervalIntegrable
      (intervalDomainLift (fun x =>
        u t x * (p.a - p.b * (u t x) ^ p.α))) volume 0 1 :=
    (lift_reaction_continuousOn hsol ht0 htT).intervalIntegrable
  rw [show intervalDomainLift (fun x =>
      intervalDomainLpDiffusionTest pExp u t x *
        (u t x * (p.a - p.b * (u t x) ^ p.α))) =
      fun y => intervalDomainLift (intervalDomainLpDiffusionTest pExp u t) y *
        intervalDomainLift (fun x =>
          u t x * (p.a - p.b * (u t x) ^ p.α)) y by
    funext y
    exact intervalDomainLift_mul _ _ y]
  exact hreact.continuousOn_mul htest
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem pdeIntegral
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomain.integral (intervalDomainLpEnergyWeightedTimeTerm pExp u t) =
      intervalDomainLpDiffusionIntegral pExp u t -
        p.χ₀ * lpChemotaxisIntegralM p pExp u v t +
          intervalDomainLpLogisticIntegral p pExp u t := by
  classical
  have hA := lift_lp_diffusion_intervalIntegrable (pExp := pExp) hsol ht0 htT
  have hB := lift_lp_chemotaxisM_intervalIntegrable (pExp := pExp) hsol ht0 htT
  have hC := lift_lp_logistic_intervalIntegrable (pExp := pExp) hsol ht0 htT
  have hAB := hA.sub (hB.const_mul p.χ₀)
  let A : ℝ → ℝ := intervalDomainLift (fun x =>
    intervalDomainLpDiffusionTest pExp u t x * intervalDomain.laplacian (u t) x)
  let B : ℝ → ℝ := intervalDomainLift (fun x =>
    intervalDomainLpDiffusionTest pExp u t x *
      intervalDomainChemotaxisDivM p (u t) (v t) x)
  let C : ℝ → ℝ := intervalDomainLift (fun x =>
    intervalDomainLpDiffusionTest pExp u t x *
      (u t x * (p.a - p.b * (u t x) ^ p.α)))
  have hcomb : (∫ y in (0 : ℝ)..1, A y - p.χ₀ * B y + C y) =
      (∫ y in (0 : ℝ)..1, A y) - p.χ₀ * (∫ y in (0 : ℝ)..1, B y) +
        ∫ y in (0 : ℝ)..1, C y := by
    rw [intervalIntegral.integral_add hAB hC,
      intervalIntegral.integral_sub hA (hB.const_mul p.χ₀),
      intervalIntegral.integral_const_mul]
  unfold intervalDomainLpDiffusionIntegral lpChemotaxisIntegralM
    intervalDomainLpLogisticIntegral
  change (∫ y in (0 : ℝ)..1,
      intervalDomainLift (intervalDomainLpEnergyWeightedTimeTerm pExp u t) y) =
    (∫ y in (0 : ℝ)..1, A y) - p.χ₀ * (∫ y in (0 : ℝ)..1, B y) +
      ∫ y in (0 : ℝ)..1, C y
  rw [← hcomb]
  refine intervalIntegral.integral_congr_ae ?_
  have hne1 : ∀ᵐ y ∂volume, y ≠ (1 : ℝ) := by
    rw [ae_iff]
    simp
  filter_upwards [hne1] with y hyne hy
  rw [Set.uIoc_of_le zero_le_one] at hy
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hy.1, lt_of_le_of_ne hy.2 hyne⟩
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hyIoo
  have hx : (⟨y, hyIcc⟩ : intervalDomain.Point) ∈ intervalDomainM.inside := hyIoo
  have hpde := hsol.2.2.2.2.1 t ⟨y, hyIcc⟩ ht0 htT hx
  have hpde' : intervalDomain.timeDeriv u t ⟨y, hyIcc⟩ =
      intervalDomain.laplacian (u t) ⟨y, hyIcc⟩ -
        p.χ₀ * intervalDomainChemotaxisDivM p (u t) (v t) ⟨y, hyIcc⟩ +
          u t ⟨y, hyIcc⟩ *
            (p.a - p.b * (u t ⟨y, hyIcc⟩) ^ p.α) := hpde
  have hlift : ∀ f : intervalDomain.Point → ℝ,
      intervalDomainLift f y = f ⟨y, hyIcc⟩ := by
    intro f
    simp [intervalDomainLift, hyIcc]
  simp only [hlift]
  unfold intervalDomainLpEnergyWeightedTimeTerm
  rw [hpde']
  have hupos : 0 < u t ⟨y, hyIcc⟩ := _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht0 htT ⟨y, hyIcc⟩
  simp [A, B, C, intervalDomainLift, intervalDomainLpDiffusionTest,
    hyIcc, abs_of_pos hupos]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem diffusion_ibp
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomainLpDiffusionIntegral pExp u t =
      intervalDomainNeumannBoundaryTerm
          (intervalDomainLpDiffusionTest pExp u t) (u t) -
        intervalDomainLpDiffusionDissipation pExp u t := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hCu : ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc 0 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).1.1
  have htestC2 := diffusionTest_contDiffOn_two (pExp := pExp) hsol ht0 htT
  have hd0 := derivWithin_left_zero hsol ht0 htT u (Or.inl rfl)
  have hd1 := derivWithin_right_zero hsol ht0 htT u (Or.inl rfl)
  have htest_cont := htestC2.continuousOn
  have hu1_cont := deriv_intervalDomainLift_continuousOn_Icc_of_regularity
    hCu hd0 hd1
  have htest_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt
        (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
        (deriv (intervalDomainLift
          (intervalDomainLpDiffusionTest pExp u t)) x) (Set.Ioi x) x :=
    fun x hx => (hasDerivAt_of_contDiffOn_two_interior htestC2 hx).hasDerivWithinAt
  have hu_deriv2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (deriv (intervalDomainLift (u t)))
        (deriv (deriv (intervalDomainLift (u t))) x) (Set.Ioi x) x :=
    fun x hx =>
      (hasDerivAt_deriv_of_contDiffOn_two_interior hCu hx).hasDerivWithinAt
  have htest1_int := intervalIntegrable_deriv_of_contDiffOn_two htestC2
  have hu2_int := intervalIntegrable_deriv_deriv_of_contDiffOn_two hCu
  have hbdryR : deriv (intervalDomainLift (u t)) 1 =
      intervalDomain.normalDeriv (u t) intervalDomainRightEndpoint := by
    rw [deriv_intervalDomainLift_eq_zero_at_one (u t)]
    exact (hsol.2.2.2.2.2.2 t intervalDomainRightEndpoint ht0 htT
      rightEndpoint_mem_boundaryM).1.symm
  have hbdryL : deriv (intervalDomainLift (u t)) 0 =
      intervalDomain.normalDeriv (u t) intervalDomainLeftEndpoint := by
    rw [deriv_intervalDomainLift_eq_zero_at_zero (u t)]
    exact (hsol.2.2.2.2.2.2 t intervalDomainLeftEndpoint ht0 htT
      leftEndpoint_mem_boundaryM).1.symm
  exact intervalDomain_spatial_integrationByParts_identity
    (intervalDomainLpDiffusionTest pExp u t) (u t)
    htest_cont hu1_cont htest_deriv hu_deriv2 htest1_int hu2_int hbdryR hbdryL
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem diffusion_test_deriv_eq
    {p : CM2Params} {T t pExp y : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    deriv (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t)) y =
      (pExp - 1) * (intervalDomainLift (u t) y) ^ (pExp - 2) *
        deriv (intervalDomainLift (u t)) y := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hclosed := (hsol.regularity.2.2.2.2.1 t ht).1
  by_cases hy0 : y = 0
  · subst y
    rw [deriv_intervalDomainLift_eq_zero_at_zero (intervalDomainLpDiffusionTest pExp u t),
        hclosed.2.1]
    ring
  by_cases hy1 : y = 1
  · subst y
    rw [deriv_intervalDomainLift_eq_zero_at_one (intervalDomainLpDiffusionTest pExp u t),
        hclosed.2.2]
    ring
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hy.1 (fun h => hy0 h.symm), lt_of_le_of_ne hy.2 hy1⟩
  have hu_has : HasDerivAt (intervalDomainLift (u t))
      (deriv (intervalDomainLift (u t)) y) y :=
    hasDerivAt_of_contDiffOn_two_interior hclosed.1 hyIoo
  have hu_pos : 0 < intervalDomainLift (u t) y :=
    lift_u_pos_Icc hsol ht0 htT y (Set.Ioo_subset_Icc_self hyIoo)
  have hpow0 := hu_has.rpow_const (p := pExp - 1)
    (Or.inl (ne_of_gt hu_pos))
  have hpow : HasDerivAt
      (fun z => (intervalDomainLift (u t) z) ^ (pExp - 1))
      (deriv (intervalDomainLift (u t)) y * (pExp - 1) *
        (intervalDomainLift (u t) y) ^ (pExp - 2)) y := by
    refine hpow0.congr_deriv ?_
    ring_nf
  have heq : intervalDomainLift (intervalDomainLpDiffusionTest pExp u t)
      =ᶠ[𝓝 y] fun z => (intervalDomainLift (u t) z) ^ (pExp - 1) := by
    filter_upwards [Ioo_mem_nhds hyIoo.1 hyIoo.2] with z hz
    have hzIcc := Set.Ioo_subset_Icc_self hz
    have hpos : 0 < u t (⟨z, hzIcc⟩ : intervalDomain.Point) :=
      _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht0 htT ⟨z, hzIcc⟩
    simp only [intervalDomainLift, hzIcc, dif_pos, intervalDomainLpDiffusionTest,
      abs_of_pos hpos]
    rw [show pExp - 1 = (pExp - 2) + 1 by ring,
      Real.rpow_add hpos, Real.rpow_one]
  have htest := hpow.congr_of_eventuallyEq heq
  rw [htest.deriv]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem diffusion_dissipation_eq
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomainLpDiffusionDissipation pExp u t =
      (pExp - 1) * intervalDomainLpWeightedGradientDissipation pExp u t := by
  unfold intervalDomainLpDiffusionDissipation intervalDomainDerivativePairIntegral
  unfold intervalDomainLpWeightedGradientDissipation
  change (∫ y in (0 : ℝ)..1, _) = (pExp - 1) * intervalDomainIntegral _
  unfold intervalDomainIntegral
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le zero_le_one] at hy
  rw [diffusion_test_deriv_eq (pExp := pExp) hsol ht0 htT hy]
  simp [intervalDomainLift, hy, intervalDomain, intervalDomainGradNorm, sq_abs]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem chemotaxis_ibp
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    -p.χ₀ * lpChemotaxisIntegralM p pExp u v t =
      p.χ₀ * (pExp - 1) * lpSignedCrossIntegralM p pExp u v t := by
  let test : ℝ → ℝ :=
    intervalDomainLift (intervalDomainLpDiffusionTest pExp u t)
  let F : ℝ → ℝ := intervalFluxM p (u t) (v t)
  have htestC2 := diffusionTest_contDiffOn_two (pExp := pExp) hsol ht0 htT
  have htest_cont : ContinuousOn test (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact htestC2.continuousOn
  have hF_cont : ContinuousOn F (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (fluxM_contDiffOn_Icc hsol ht0 htT).continuousOn
  have htest_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt test (deriv test x) x := by
    intro x hx
    exact ((htestC2.mono Set.Ioo_subset_Icc_self).differentiableOn
      (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hx) |>.hasDerivAt
  have hF_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F (deriv F x) x := by
    intro x hx
    exact ((fluxM_contDiffOn_Ioo hsol ht0 htT).differentiableOn
      (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hx) |>.hasDerivAt
  have htest_int := intervalIntegrable_deriv_of_contDiffOn_two htestC2
  have hF_int := deriv_fluxM_intervalIntegrable hsol ht0 htT
  obtain ⟨hF0, hF1⟩ := fluxM_endpoint_zero hsol ht0 htT
  have hibp : (∫ y in (0 : ℝ)..1, test y * deriv F y) =
      -∫ y in (0 : ℝ)..1, deriv test y * F y :=
    intervalFluxByParts_open htest_cont hF_cont htest_deriv hF_deriv
      htest_int hF_int hF0 hF1
  have hchem : lpChemotaxisIntegralM p pExp u v t =
      ∫ y in (0 : ℝ)..1, test y * deriv F y := by
    unfold lpChemotaxisIntegralM
    change intervalDomainIntegral _ = _
    unfold intervalDomainIntegral
    refine intervalIntegral.integral_congr ?_
    intro y hy
    rw [Set.uIcc_of_le zero_le_one] at hy
    have hdiv : intervalDomainLift
        (intervalDomainChemotaxisDivM p (u t) (v t)) y = deriv F y := by
      simp only [intervalDomainLift, hy, dif_pos]
      change deriv (fun z =>
        (intervalDomainLift (u t) z) ^ p.m * deriv (intervalDomainLift (v t)) z /
          (1 + intervalDomainLift (v t) z) ^ p.β) y = deriv F y
      rfl
    calc
      intervalDomainLift (fun x => intervalDomainLpDiffusionTest pExp u t x *
          intervalDomainChemotaxisDivM p (u t) (v t) x) y =
        intervalDomainLift (intervalDomainLpDiffusionTest pExp u t) y *
          intervalDomainLift (intervalDomainChemotaxisDivM p (u t) (v t)) y :=
        intervalDomainLift_mul _ _ y
      _ = test y * deriv F y := by rw [hdiv]
  have hcross : (∫ y in (0 : ℝ)..1, deriv test y * F y) =
      (pExp - 1) * lpSignedCrossIntegralM p pExp u v t := by
    unfold lpSignedCrossIntegralM
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [Set.uIcc_of_le zero_le_one] at hy
    rw [show deriv test y =
        (pExp - 1) * (intervalDomainLift (u t) y) ^ (pExp - 2) *
          deriv (intervalDomainLift (u t)) y by
      dsimp [test]
      exact diffusion_test_deriv_eq (pExp := pExp) hsol ht0 htT hy]
    have hu := lift_u_pos_Icc hsol ht0 htT y hy
    have hpowers : (intervalDomainLift (u t) y) ^ (pExp - 2) *
        (intervalDomainLift (u t) y) ^ p.m =
          (intervalDomainLift (u t) y) ^ (pExp + p.m - 2) := by
      rw [← Real.rpow_add hu]
      congr 1
      ring
    dsimp [F, intervalFluxM]
    calc
      (pExp - 1) * (intervalDomainLift (u t) y) ^ (pExp - 2) *
          deriv (intervalDomainLift (u t)) y *
          ((intervalDomainLift (u t) y) ^ p.m *
            deriv (intervalDomainLift (v t)) y /
              (1 + intervalDomainLift (v t) y) ^ p.β) =
        (pExp - 1) *
          ((intervalDomainLift (u t) y) ^ (pExp - 2) *
            (intervalDomainLift (u t) y) ^ p.m) *
          deriv (intervalDomainLift (u t)) y *
          deriv (intervalDomainLift (v t)) y /
            (1 + intervalDomainLift (v t) y) ^ p.β := by ring
      _ = (pExp - 1) *
          ((intervalDomainLift (u t) y) ^ (pExp + p.m - 2) *
            deriv (intervalDomainLift (u t)) y *
            deriv (intervalDomainLift (v t)) y /
              (1 + intervalDomainLift (v t) y) ^ p.β) := by
        rw [hpowers]
        ring
  rw [hchem, hibp, hcross]
  ring
end
end Chemotaxis.Paper2.IntervalDomainM
end

section
open Filter MeasureTheory Set Topology
open scoped Topology Interval
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalFullKernelRegularity
open Chemotaxis.Poincare
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem liftRepr_eq_left
    (w : intervalDomainPoint → ℝ) {x : ℝ} (hx : x ≤ 0) :
    liftRepr w x = intervalDomainLift w 0 := by
  have hmin : min (1 : ℝ) x = x := min_eq_right (by linarith)
  simp [liftRepr, clamp01, hmin, max_eq_left hx]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem liftRepr_eq_right
    (w : intervalDomainPoint → ℝ) {x : ℝ} (hx : 1 ≤ x) :
    liftRepr w x = intervalDomainLift w 1 := by
  have hmin : min (1 : ℝ) x = 1 := min_eq_left hx
  simp [liftRepr, clamp01, hmin]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The clamped representative of a Neumann `C²` profile has the physical
spatial derivative at every point of the closed interval. -/
theorem liftRepr_hasDerivAt_Icc_of_neumann
    {w : intervalDomainPoint → ℝ}
    (hw : ContDiffOn ℝ 2 (intervalDomainLift w) (Icc (0 : ℝ) 1))
    (hneu0 : derivWithin (intervalDomainLift w) (Icc (0 : ℝ) 1) 0 = 0)
    (hneu1 : derivWithin (intervalDomainLift w) (Icc (0 : ℝ) 1) 1 = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (liftRepr w) (deriv (intervalDomainLift w) x) x := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · have hleft : HasDerivWithinAt (liftRepr w) 0 (Iic (0 : ℝ)) 0 := by
      exact (hasDerivAt_const (0 : ℝ) (intervalDomainLift w 0)).hasDerivWithinAt.congr
        (fun y hy ↦ liftRepr_eq_left w hy) (by simp [liftRepr_eq_on_Icc])
    have hright0 : HasDerivWithinAt (intervalDomainLift w) 0
        (Icc (0 : ℝ) 1) 0 := by
      simpa [hneu0] using
        (hw.differentiableOn (by norm_num) 0 ⟨le_rfl, zero_le_one⟩).hasDerivWithinAt
    have hright : HasDerivWithinAt (liftRepr w) 0
        (Icc (0 : ℝ) 1) 0 :=
      hright0.congr_of_mem (fun y hy ↦ liftRepr_eq_on_Icc hy) ⟨le_rfl, zero_le_one⟩
    have hunion := hleft.union hright
    have hnhds : Iic (0 : ℝ) ∪ Icc (0 : ℝ) 1 ∈ nhds (0 : ℝ) := by
      apply mem_of_superset (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))
      intro y hy
      by_cases hy0 : y ≤ 0
      · exact Or.inl hy0
      · exact Or.inr ⟨le_of_not_ge hy0, hy⟩
    have hzero : HasDerivAt (liftRepr w) 0 0 := hunion.hasDerivAt hnhds
    simpa [deriv_intervalDomainLift_eq_zero_at_zero] using hzero
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · have hleft0 : HasDerivWithinAt (intervalDomainLift w) 0
          (Icc (0 : ℝ) 1) 1 := by
        simpa [hneu1] using
          (hw.differentiableOn (by norm_num) 1 ⟨zero_le_one, le_rfl⟩).hasDerivWithinAt
      have hleft : HasDerivWithinAt (liftRepr w) 0
          (Icc (0 : ℝ) 1) 1 :=
        hleft0.congr_of_mem (fun y hy ↦ liftRepr_eq_on_Icc hy) ⟨zero_le_one, le_rfl⟩
      have hright : HasDerivWithinAt (liftRepr w) 0 (Ici (1 : ℝ)) 1 := by
        exact (hasDerivAt_const (1 : ℝ) (intervalDomainLift w 1)).hasDerivWithinAt.congr
          (fun y hy ↦ liftRepr_eq_right w hy) (by simp [liftRepr_eq_on_Icc])
      have hunion := hleft.union hright
      have hnhds : Icc (0 : ℝ) 1 ∪ Ici (1 : ℝ) ∈ nhds (1 : ℝ) := by
        apply mem_of_superset (Ici_mem_nhds (show (0 : ℝ) < 1 by norm_num))
        intro y hy
        by_cases hy1 : y ≤ 1
        · exact Or.inl ⟨hy, hy1⟩
        · exact Or.inr (le_of_not_ge hy1)
      have hone : HasDerivAt (liftRepr w) 0 1 := hunion.hasDerivAt hnhds
      simpa [deriv_intervalDomainLift_eq_zero_at_one] using hone
    · have hwithin :=
        (hw.differentiableOn (by norm_num) x hx).hasDerivWithinAt
      rw [deriv_eq_derivWithin_interior ⟨hx0, hx1⟩]
      exact (hwithin.congr_of_mem (fun y hy ↦ liftRepr_eq_on_Icc hy) hx).hasDerivAt
        (Icc_mem_nhds hx0 hx1)
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem solution_lift_pos_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (u t) x := by
  intro x hx
  exact (_root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht.1 ht.2 ⟨x, hx⟩).trans_eq
    (intervalDomainLift_apply_of_mem (u t) hx).symm
end
end Chemotaxis.Paper2.IntervalDomainM
end

section
open MeasureTheory Set
open scoped Interval
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem minimalPowerSlope_pos
    (p : CM2Params) {uStar uBar : ℝ}
    (huStar : 0 < uStar) (huBar : 0 < uBar) :
    0 < minimalPowerSlope p uStar uBar := by
  unfold minimalPowerSlope
  split_ifs
  · exact Real.rpow_pos_of_pos huStar _
  · exact mul_pos p.hγ (Real.rpow_pos_of_pos huBar _)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- `GammaMinimalFormula` is the slope times the eventual upper bound. -/
theorem GammaMinimalFormula_eq_slope_mul
    (p : CM2Params) {uStar uBar : ℝ} (huBar : 0 < uBar) :
    GammaMinimalFormula p.γ uStar uBar =
      minimalPowerSlope p uStar uBar * uBar := by
  unfold GammaMinimalFormula minimalPowerSlope
  by_cases hγ : p.γ ≤ 1
  · simp [hγ]
  · simp only [hγ, if_false]
    have hadd := Real.rpow_add huBar (p.γ - 1) 1
    rw [Real.rpow_one] at hadd
    calc
      p.γ * uBar ^ p.γ = p.γ * uBar ^ (p.γ - 1 + 1) := by
        congr 1
        ring_nf
      _ = p.γ * (uBar ^ (p.γ - 1) * uBar) := by rw [hadd]
      _ = p.γ * uBar ^ (p.γ - 1) * uBar := by ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem rpow_tangent_le
    {γ a b : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hb : 0 < b) (hba : b ≤ a) :
    a ^ γ - b ^ γ ≤ γ * b ^ (γ - 1) * (a - b) := by
  rcases eq_or_lt_of_le hba with rfl | hlt
  · simp
  have hconc : ConcaveOn ℝ (Ici 0) (fun x : ℝ ↦ x ^ γ) :=
    Real.concaveOn_rpow hγ0.le hγ1.le
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ γ)
      (γ * b ^ (γ - 1)) b := by
    simpa [mul_comm] using
      (Real.hasDerivAt_rpow_const (x := b) (p := γ) (Or.inl hb.ne'))
  have hslope := hconc.slope_le_of_hasDerivAt
    (show b ∈ Ici (0 : ℝ) from hb.le)
    (show a ∈ Ici (0 : ℝ) from (hb.trans_le hba).le) hlt hd
  rw [slope_def_field] at hslope
  have hsub : 0 < a - b := sub_pos.mpr hlt
  exact (div_le_iff₀ hsub).mp hslope
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- For `0 < gamma ≤ 1`, comparison with the fixed positive mass level avoids
the false zero-based Lipschitz estimate. -/
theorem abs_rpow_sub_fixed_le
    {γ z uStar : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hz : 0 ≤ z) (huStar : 0 < uStar) :
    |z ^ γ - uStar ^ γ| ≤
      uStar ^ (γ - 1) * |z - uStar| := by
  rcases le_total z uStar with hzu | huz
  · have hpow : z ^ γ ≤ uStar ^ γ :=
      Real.rpow_le_rpow hz hzu hγ0.le
    let q : ℝ := z / uStar
    have hq0 : 0 ≤ q := div_nonneg hz huStar.le
    have hq1 : q ≤ 1 := (div_le_one huStar).2 hzu
    have hqpow : q ≤ q ^ γ := by
      simpa [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_ge'
          (x := q) (y := 1) (z := γ) hq0 hq1 hγ0.le hγ1)
    have hzrep : z = uStar * q := by
      dsimp [q]
      field_simp [huStar.ne']
    have hzpow : z ^ γ = uStar ^ γ * q ^ γ := by
      rw [hzrep, Real.mul_rpow huStar.le hq0]
    have huadd := Real.rpow_add huStar (γ - 1) 1
    rw [Real.rpow_one] at huadd
    have hscale :
        uStar ^ (γ - 1) * (uStar - z) =
          uStar ^ γ * (1 - q) := by
      calc
        uStar ^ (γ - 1) * (uStar - z) =
            uStar ^ (γ - 1) * uStar * (1 - q) := by
              rw [hzrep]
              ring
        _ = uStar ^ (γ - 1 + 1) * (1 - q) := by rw [huadd]
        _ = uStar ^ γ * (1 - q) := by
          congr 2
          ring
    rw [abs_of_nonpos (sub_nonpos.mpr hpow),
      abs_of_nonpos (sub_nonpos.mpr hzu)]
    rw [show -(z ^ γ - uStar ^ γ) = uStar ^ γ - z ^ γ by ring,
      show -(z - uStar) = uStar - z by ring, hzpow, hscale]
    have hscaled := mul_le_mul_of_nonneg_left hqpow
      (Real.rpow_pos_of_pos huStar γ).le
    nlinarith
  · have hpow : uStar ^ γ ≤ z ^ γ :=
      Real.rpow_le_rpow huStar.le huz hγ0.le
    rw [abs_of_nonneg (sub_nonneg.mpr hpow),
      abs_of_nonneg (sub_nonneg.mpr huz)]
    rcases eq_or_lt_of_le hγ1 with rfl | hγ1lt
    · simp
    · have htan := rpow_tangent_le hγ0 hγ1lt huStar huz
      have hfactor :
          γ * uStar ^ (γ - 1) * (z - uStar) ≤
            uStar ^ (γ - 1) * (z - uStar) := by
        have hpow0 : 0 ≤ uStar ^ (γ - 1) :=
          (Real.rpow_pos_of_pos huStar _).le
        have hsub0 : 0 ≤ z - uStar := sub_nonneg.mpr huz
        nlinarith [mul_nonneg hpow0 hsub0]
      exact htan.trans hfactor
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The exact paper coefficient controls every source-power difference on the
eventual box `0 ≤ z ≤ uBar`, provided the conserved mean also lies in it. -/
theorem abs_powerDifference_le_minimalPowerSlope
    (p : CM2Params) {z uStar uBar : ℝ}
    (hz : 0 ≤ z) (hzBar : z ≤ uBar)
    (huStar : 0 < uStar) (huStarBar : uStar ≤ uBar) :
    |z ^ p.γ - uStar ^ p.γ| ≤
      minimalPowerSlope p uStar uBar * |z - uStar| := by
  unfold minimalPowerSlope
  by_cases hγ1 : p.γ ≤ 1
  · rw [if_pos hγ1]
    exact abs_rpow_sub_fixed_le p.hγ hγ1 hz huStar
  · rw [if_neg hγ1]
    exact rpow_lipschitz_on_Icc_zeroM_of_one_le_gamma
      (le_of_not_ge hγ1) (huStar.le.trans huStarBar)
      ⟨hz, hzBar⟩ ⟨huStar.le, huStarBar⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Squared form used under the spatial integral. -/
theorem powerDifference_sq_le_minimalPowerSlope_sq
    (p : CM2Params) {z uStar uBar : ℝ}
    (hz : 0 ≤ z) (hzBar : z ≤ uBar)
    (huStar : 0 < uStar) (huStarBar : uStar ≤ uBar) :
    (z ^ p.γ - uStar ^ p.γ) ^ 2 ≤
      minimalPowerSlope p uStar uBar ^ 2 * (z - uStar) ^ 2 := by
  have h := abs_powerDifference_le_minimalPowerSlope
    p hz hzBar huStar huStarBar
  have hslope0 : 0 ≤ minimalPowerSlope p uStar uBar :=
    (minimalPowerSlope_pos p huStar (huStar.trans_le huStarBar)).le
  have hmul0 : 0 ≤ minimalPowerSlope p uStar uBar * |z - uStar| :=
    mul_nonneg hslope0 (abs_nonneg _)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  simpa [sq_abs, mul_pow] using hsq
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Integrated power-difference estimate on one eventual minimal-model box.
The positive reference mass must lie below the box height; this fact is
supplied dynamically from mass conservation and the same upper bound. -/
theorem intervalDomain_minimal_powerDifference_integral_le
    {p : CM2Params} {T t uStar uBar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (huStar : 0 < uStar) (huStarBar : uStar ≤ uBar)
    (hupper : ∀ x : intervalDomainPoint, u t x ≤ uBar) :
    (∫ y in (0 : ℝ)..1,
        (intervalDomainLift (u t) y ^ p.γ - uStar ^ p.γ) ^ 2) ≤
      minimalPowerSlope p uStar uBar ^ 2 *
        (∫ y in (0 : ℝ)..1,
          (intervalDomainLift (u t) y - uStar) ^ 2) := by
  let U : ℝ → ℝ := intervalDomainLift (u t)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hUcont : ContinuousOn U (Set.Icc (0 : ℝ) 1) := by
    simpa [U] using ((hsol.regularity.2.2.2.2.1 t ht).1.1).continuousOn
  have hUpos : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < U y := by
    intro y hy
    simp only [U, intervalDomainLift, hy, dif_pos]
    exact hsol.u_pos_prime ht0 htT
  have hUupper : ∀ y ∈ Set.Icc (0 : ℝ) 1, U y ≤ uBar := by
    intro y hy
    simpa [U, intervalDomainLift, hy] using
      hupper (⟨y, hy⟩ : intervalDomainPoint)
  have hleftCont : ContinuousOn
      (fun y => (U y ^ p.γ - uStar ^ p.γ) ^ 2)
      (Set.Icc (0 : ℝ) 1) :=
    ((hUcont.rpow_const
      (fun y hy => Or.inl (ne_of_gt (hUpos y hy)))).sub continuousOn_const).pow 2
  have hrightCont : ContinuousOn
      (fun y => minimalPowerSlope p uStar uBar ^ 2 *
        (U y - uStar) ^ 2) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.mul ((hUcont.sub continuousOn_const).pow 2)
  have hleftInt : IntervalIntegrable
      (fun y => (U y ^ p.γ - uStar ^ p.γ) ^ 2) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hleftCont
  have hrightInt : IntervalIntegrable
      (fun y => minimalPowerSlope p uStar uBar ^ 2 *
        (U y - uStar) ^ 2) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hrightCont
  calc
    (∫ y in (0 : ℝ)..1, (U y ^ p.γ - uStar ^ p.γ) ^ 2) ≤
        ∫ y in (0 : ℝ)..1,
          minimalPowerSlope p uStar uBar ^ 2 * (U y - uStar) ^ 2 := by
      exact intervalIntegral.integral_mono_on (by norm_num) hleftInt hrightInt
        (fun y hy => powerDifference_sq_le_minimalPowerSlope_sq p
          (hUpos y hy).le (hUupper y hy) huStar huStarBar)
    _ = minimalPowerSlope p uStar uBar ^ 2 *
          (∫ y in (0 : ℝ)..1, (U y - uStar) ^ 2) := by
      rw [intervalIntegral.integral_const_mul]
end
end Chemotaxis.Paper3
end

section
open MeasureTheory Set
open scoped Interval
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalFullKernelRegularity
open Chemotaxis.Poincare
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Sharp Neumann Poincaré inequality for one positive classical slice with
mass `uStar`, written in the lifted fields used by the entropy calculation. -/
theorem intervalDomain_classicalSlice_poincare_sharp
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hmass : intervalDomain.integral (u t) = uStar) :
    Real.pi ^ 2 * (∫ x in (0 : ℝ)..1,
        (intervalDomainLift (u t) x - uStar) ^ 2) ≤
      ∫ x in (0 : ℝ)..1,
        (deriv (intervalDomainLift (u t)) x) ^ 2 := by
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let F : ℝ → ℝ := liftRepr (u t)
  let Ux : ℝ → ℝ := deriv U
  have ht : t ∈ Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hU2 : ContDiffOn ℝ 2 U (Icc (0 : ℝ) 1) := by
    simpa [U] using (hsol.regularity.2.2.2.2.1 t ht).1.1
  have hneu0 : derivWithin U (Icc (0 : ℝ) 1) 0 = 0 := by
    simpa [U] using derivWithin_left_zero hsol ht0 htT u (Or.inl rfl)
  have hneu1 : derivWithin U (Icc (0 : ℝ) 1) 1 = 0 := by
    simpa [U] using derivWithin_right_zero hsol ht0 htT u (Or.inl rfl)
  have hUx1 : ContDiffOn ℝ 1 Ux (Icc (0 : ℝ) 1) := by
    simpa [U, Ux] using deriv_lift_contDiffOn_one_Icc hU2 hneu0 hneu1
  have hFcont : ContinuousOn F (Icc (0 : ℝ) 1) := by
    exact (liftRepr_continuous hU2.continuousOn).continuousOn
  have hFderiv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt F (Ux x) x := by
    intro x hx
    simpa [F, U, Ux] using liftRepr_hasDerivAt_Icc_of_neumann hU2 hneu0 hneu1 x hx
  have hUxInt : IntervalIntegrable Ux volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hUx1.continuousOn
  have hUxSqInt : IntervalIntegrable (fun x ↦ Ux x ^ 2) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    have hsimpa := hUx1.continuousOn.pow 2
    simp only [zero_le_one, uIcc_of_le] at hsimpa ⊢; exact hsimpa
  have hp := poincare_unit_interval_sharp hFcont hFderiv hUxInt hUxSqInt
  have hmean : (∫ x in (0 : ℝ)..1, F x) = uStar := by
    calc
      (∫ x in (0 : ℝ)..1, F x) =
          ∫ x in (0 : ℝ)..1, U x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
        exact liftRepr_eq_on_Icc hx
      _ = uStar := hmass
  have hL2 : (∫ x in (0 : ℝ)..1, (intervalDomainLift (u t) x - uStar) ^ 2) =
      ∫ x in (0 : ℝ)..1, (F x - uStar) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    change (intervalDomainLift (u t) x - uStar) ^ 2 = (F x - uStar) ^ 2
    rw [show F x = intervalDomainLift (u t) x by
      exact liftRepr_eq_on_Icc hx]
  rw [hL2]
  calc
    Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, (F x - uStar) ^ 2 ≤
        ∫ x in (0 : ℝ)..1, Ux x ^ 2 := by
      simpa [hmean] using hp
    _ = ∫ x in (0 : ℝ)..1,
        (deriv (intervalDomainLift (u t)) x) ^ 2 := by rfl
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem deriv_v_continuousOn_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ContinuousOn (deriv (intervalDomainLift (v t))) (Set.Icc (0 : ℝ) 1) := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hV := (hsol.regularity.2.2.2.2.1 t ht).2
  have hdw0 : derivWithin (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) 0 = 0 := by
    let X0 : intervalDomain.Point := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    have hbd : X0 ∈ intervalDomainM.boundary := Or.inl rfl
    have hN := (hsol.neumann ht.1 ht.2 hbd).2
    have hnormal : derivWithin (intervalDomainLift (v t)) (Set.Ici (0 : ℝ)) 0 = 0 := by
      simpa [intervalDomainM, intervalDomainNormalDeriv, X0] using hN
    have hsets : (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᶠ[𝓝 (0 : ℝ)] Set.Ici 0 := by
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with y hy
      apply propext
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, le_of_lt hy⟩
    rwa [derivWithin_congr_set hsets]
  have hdw1 : derivWithin (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) 1 = 0 := by
    let X1 : intervalDomain.Point := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
    have hbd : X1 ∈ intervalDomainM.boundary := Or.inr rfl
    have hN := (hsol.neumann ht.1 ht.2 hbd).2
    have hnormal : derivWithin (intervalDomainLift (v t)) (Set.Iic (1 : ℝ)) 1 = 0 := by
      simpa [intervalDomainM, intervalDomainNormalDeriv, X1] using hN
    have hsets : (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᶠ[𝓝 (1 : ℝ)] Set.Iic 1 := by
      filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with y hy
      apply propext
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨le_of_lt hy, h⟩
    rwa [derivWithin_congr_set hsets]
  exact deriv_intervalDomainLift_continuousOn_Icc_of_regularity
    hV.1 hdw0 hdw1
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
open Chemotaxis.Paper2.IntervalDomainEnergyStep
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem lpEnergy_eq_lift_power_of_solution
    {p : CM2Params} {T t q : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomainLpEnergy q u t =
      ∫ x in (0 : ℝ)..1, intervalDomainLift (u t) x ^ q := by
  rw [intervalDomainLpEnergy_eq_powerEnergy_of_pos
    (fun x => _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht0 htT x)]
  rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem lpEnergy_hasDerivAt_of_solution
    {p : CM2Params} {T t q : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    HasDerivAt (fun s => intervalDomainLpEnergy q u s)
      (deriv (fun s => intervalDomainLpEnergy q u s) t) t := by
  have hpow := powerEnergy_hasDerivAt (q := q) hsol ⟨ht0, htT⟩
  have heq : (fun s => intervalDomainLpEnergy q u s) =ᶠ[nhds t]
      fun s => intervalDomainPowerEnergy q u s := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, htT⟩] with s hs
    exact intervalDomainLpEnergy_eq_powerEnergy_of_pos
      (fun x => _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol hs.1 hs.2 x)
  exact (heq.hasDerivAt_iff.mpr hpow).differentiableAt.hasDerivAt
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
open Chemotaxis.Paper2.IntervalDomainEnergyStep
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The printed critical threshold leaves a nonempty interval of admissible
seed exponents above the Corollary 2.1 threshold. -/
theorem exists_critical_seed_exponent
    (p : CM2Params) (hbeta : 1 ≤ p.β)
    (hchi : 0 < p.χ₀) (hthreshold : p.χ₀ < chiBeta p) :
    ∃ pExp : ℝ,
      max 1 (p.γ * (p.N : ℝ) / 2) < pExp ∧
        pExp < (2 * p.β - 1) / p.χ₀ := by
  let eta : ℝ := 2 * p.β - 1
  let q : ℝ := p.γ * (p.N : ℝ)
  let d : ℝ := max 2 q
  have heta : 0 < eta := by dsimp [eta]; linarith
  have hq : 0 < q := by
    dsimp [q]
    exact mul_pos p.hγ (by exact_mod_cast p.hN)
  have hd : 0 < d := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hthreshold' : p.χ₀ < 2 * eta / d := by
    simpa [chiBeta, eta, q, d] using hthreshold
  have hchid : p.χ₀ * d < 2 * eta :=
    (lt_div_iff₀ hd).mp hthreshold'
  have hdhalf : d / 2 < eta / p.χ₀ := by
    rw [div_lt_div_iff₀ (by norm_num) hchi]
    nlinarith
  have hmaxeq : d / 2 = max 1 (q / 2) := by
    by_cases hq2 : q ≤ 2
    · have hdEq : d = 2 := by simp [d, max_eq_left hq2]
      have hqhalf : q / 2 ≤ 1 := by linarith
      rw [hdEq, max_eq_left hqhalf]
      norm_num
    · have h2q : 2 ≤ q := (lt_of_not_ge hq2).le
      have hdEq : d = q := by simp [d, max_eq_right h2q]
      have hqhalf : 1 ≤ q / 2 := by linarith
      rw [hdEq, max_eq_right hqhalf]
  let lower : ℝ := max 1 (q / 2)
  let upper : ℝ := eta / p.χ₀
  let pExp : ℝ := (lower + upper) / 2
  have hlu : lower < upper := by
    dsimp [lower, upper]
    rw [← hmaxeq]
    exact hdhalf
  refine ⟨pExp, ?_, ?_⟩
  · dsimp [pExp]
    dsimp [lower, q]
    linarith
  · dsimp [pExp]
    dsimp [upper, eta]
    dsimp [lower, q] at hlu
    linarith
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Global legacy solutions transfer to the faithful domain on `m=1`. -/
theorem isPaper2GlobalClassicalSolution_intervalDomainM_of_m_eq_one
    (p : CM2Params) (hm : p.m = 1)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal : Chemotaxis.Paper2.IsPaper2GlobalClassicalSolution
      intervalDomain p u v) :
    Chemotaxis.Paper2.IsPaper2GlobalClassicalSolution
      intervalDomainM p u v := by
  intro T hT
  exact isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one
    p hm (hglobal T hT)
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2.TimeShift
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Time-shift of a classical solution**, given regularity time-shift.

If `(u, v)` is a classical solution on `[0, T]` and `0 < τ < T`, then
`(u(· + τ), v(· + τ))` is a classical solution on `[0, T − τ]`.
PDE autonomy: positivity, PDE, Neumann all hold at shifted times. -/
theorem classicalSolution_timeShift
    (hRegShift : RegularityTimeShiftWorks)
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_lt : τ < T) :
    IsPaper2ClassicalSolution intervalDomain p (T - τ)
      (fun t x => u (t + τ) x) (fun t x => v (t + τ) x) := by
  obtain ⟨hT_pos, hreg, hpos_u, hpos_v, hpde_u, hpde_v, hneumann⟩ := hsol
  refine ⟨by linarith, hRegShift hreg hτ_pos hτ_lt, ?_, ?_, ?_, ?_, ?_⟩
  · intro t x ht htTτ; exact hpos_u (t + τ) x (by linarith) (by linarith)
  · intro t x ht htTτ; exact hpos_v (t + τ) x (by linarith) (by linarith)
  · intro t x ht htTτ hx
    have hpde := hpde_u (t + τ) x (by linarith) (by linarith) hx
    simp only [intervalDomain] at hpde ⊢
    change deriv (fun s => u (s + τ) x) t = _
    have : deriv (fun s => u (s + τ) x) t = deriv (fun s => u s x) (t + τ) :=
      deriv_comp_add_const (f := fun s => u s x) (a := τ) t
    rw [this]; exact hpde
  · intro t x ht htTτ hx
    exact hpde_v (t + τ) x (by linarith) (by linarith) hx
  · intro t x ht htTτ hx
    exact hneumann (t + τ) x (by linarith) (by linarith) hx
end Chemotaxis.Paper2.TimeShift
end
end

section
open MeasureTheory Set
open scoped BigOperators Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2.IntervalChiNegH1PhysicalResolverSupBounds
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- For a classical interval solution, the concrete sup norm controls the
closed-interval lift pointwise. -/
theorem intervalDomainLift_le_supNorm_of_classical
    {p : CM2Params} {T : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ x : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    intervalDomainLift (u τ) x ≤ intervalDomain.supNorm (u τ) := by
  have hbdd :
      BddAbove (Set.range (fun y : intervalDomainPoint => |u τ y|)) :=
    Chemotaxis.Paper2.classicalSolution_u_range_bddAbove hsol hτ
  have habs :
      |u τ (⟨x, hx⟩ : intervalDomainPoint)| ≤ intervalDomain.supNorm (u τ) := by
    change
      |u τ (⟨x, hx⟩ : intervalDomainPoint)| ≤
        intervalDomainSupNorm (u τ)
    unfold intervalDomainSupNorm
    exact le_csSup hbdd ⟨(⟨x, hx⟩ : intervalDomainPoint), rfl⟩
  have hlift :
      intervalDomainLift (u τ) x = u τ (⟨x, hx⟩ : intervalDomainPoint) := by
    simp [intervalDomainLift, hx]
  rw [hlift]
  exact (le_abs_self _).trans habs
end Chemotaxis.Paper2.IntervalChiNegH1PhysicalResolverSupBounds
end
end

section
namespace Chemotaxis.Paper3
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.IntervalMildPicard
open Chemotaxis.IntervalConjugatePicard
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A bounded global orbit has a uniform spatial derivative bound after a
positive delay.  The bound is the explicit unit-window smoothing constant. -/
theorem intervalDomain_globalBounded_eventual_deriv_bound
    (p : CM2Params) (hm : p.m = 1)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomain p u v) :
    ∃ T M G : ℝ, 0 < T ∧ 0 < M ∧ 0 ≤ G ∧
      ∀ t, T ≤ t → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        |deriv (intervalDomainLift (u t)) x| ≤ G := by
  rcases huv.bounded with ⟨M₀, hM₀⟩
  rcases eventually_atTop.1 hM₀ with ⟨T₀, hT₀⟩
  let M : ℝ := max M₀ 1
  let G : ℝ := paper3MildDerivPositiveTimeConstant p M 1 1
  let T : ℝ := max (T₀ + 1) 2
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hG : 0 ≤ G := by
    dsimp [G]
    exact paper3MildDerivPositiveTimeConstant_nonneg
      p hM.le (by norm_num) (by norm_num)
  have hT : 0 < T := by
    dsimp [T]
    exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨T, M, G, hT, hM, hG, ?_⟩
  intro t ht x hx
  let a : ℝ := t - 1
  have ha : 0 < a := by
    dsimp [a, T] at *
    linarith [le_max_right (T₀ + 1) (2 : ℝ)]
  have hT₀a : T₀ ≤ a := by
    dsimp [a, T] at *
    linarith [le_max_left (T₀ + 1) (2 : ℝ)]
  have hub : ∀ s, a ≤ s → intervalDomain.supNorm (u s) ≤ M := by
    intro s has
    exact (hT₀ s (le_trans hT₀a has)).trans (le_max_left _ _)
  let D := intervalDomain_tailRestartMildData
    p hm huv.classical ha (show (0 : ℝ) < 1 by norm_num) hM hub
  have huaBound : ∀ y, |intervalDomainLift (u a) y| ≤ D.M := by
    intro y
    by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
    · have Hpos : 0 < a + 2 := by linarith
      have hsol := huv.classical (a + 2) Hpos
      have hsolM := isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one
        p hm hsol
      have hbdd : BddAbove
          (Set.range (fun z : intervalDomainPoint ↦ |u a z|)) :=
        Chemotaxis.Paper2.IntervalDomainM.solution_slice_abs_bddAbove
          hsolM ⟨ha, by linarith⟩
      have hpoint := abs_le_supNorm_of_bddAbove
        hbdd ⟨y, hy⟩
      simpa [D, intervalDomain_tailRestartMildData, intervalDomainLift, hy]
        using hpoint.trans (hub a le_rfl)
    · simp [intervalDomainLift, hy, D, intervalDomain_tailRestartMildData,
        hM.le]
  have huaMeas : AEStronglyMeasurable
      (intervalDomainLift (u a)) (intervalMeasure 1) := by
    have Hpos : 0 < a + 2 := by linarith
    have hsolM := isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one
      p hm (huv.classical (a + 2) Hpos)
    exact
      (Chemotaxis.IntervalMildPicardThreshold.intervalDomainLift_measurable_of_continuous_prime
        (Chemotaxis.Paper2.IntervalDomainM.solutionSlice_continuous
          hsolM ⟨ha, by linarith⟩)).aestronglyMeasurable
  have hder := conjugateMild_intervalDomainLift_deriv_positiveTime_explicit
    D huaBound huaMeas (tau := (1 : ℝ)) (by norm_num)
      1 le_rfl le_rfl x hx
  have hslice : D.u 1 = u t := by
    have hr : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    rw [show D.u = intervalDomainRestartTrajectory a 1 u by rfl,
      intervalDomainRestartTrajectory_eq hr]
    dsimp [a]
    congr 1
    ring
  have hsimpa := hder; simp only [hslice, ge_iff_le, G] at hsimpa ⊢; exact hsimpa
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Tail slices of a bounded global orbit share one spatial Lipschitz
constant on the closed unit interval. -/
theorem intervalDomain_globalBounded_eventual_lipschitz
    (p : CM2Params) (hm : p.m = 1)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomain p u v) :
    ∃ T G : ℝ, 0 ≤ G ∧ ∀ t, T ≤ t →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |intervalDomainLift (u t) x - intervalDomainLift (u t) y| ≤
          G * |x - y| := by
  rcases intervalDomain_globalBounded_eventual_deriv_bound p hm huv with
    ⟨T, _M, G, hT, _hM, hG, hder⟩
  refine ⟨T, G, hG, ?_⟩
  intro t ht x hx y hy
  let f : ℝ → ℝ := intervalDomainLift (u t)
  have htpos : 0 < t := lt_of_lt_of_le hT ht
  have Hpos : 0 < t + 1 := by linarith
  have hsol := huv.classical (t + 1) Hpos
  have hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    dsimp [f]
    exact ((hsol.regularity.2.2.2.2.1 t ⟨htpos, by linarith⟩).1.1).continuousOn
  have hdiff : ∀ z ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ f z := by
    intro z hz
    exact ((hsol.regularity.2.2.2.2.1 t ⟨htpos, by linarith⟩).1.1
      |>.differentiableOn (by norm_num)
      |>.mono Set.Ioo_subset_Icc_self)
      |>.differentiableAt (isOpen_Ioo.mem_nhds hz)
  have hlipOpen : LipschitzOnWith ⟨G, hG⟩ f (Set.Ioo (0 : ℝ) 1) :=
    Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (convex_Ioo (0 : ℝ) 1)
      (fun z hz ↦ (hdiff z hz).hasDerivAt.hasDerivWithinAt)
      (fun z hz ↦ by
        exact hder t ht z hz)
  have hlipClosed : LipschitzOnWith ⟨G, hG⟩ f (Set.Icc (0 : ℝ) 1) := by
    rw [← closure_Ioo (zero_ne_one' ℝ)]
    exact hlipOpen.closure (by rwa [closure_Ioo (zero_ne_one' ℝ)])
  have hdist := hlipClosed.dist_le_mul x hx y hy
  exact hdist
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
attribute [local instance] Chemotaxis.Paper3.intervalDomainNegativeMassConvergenceMetricSpace
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise absolute control bounds the concrete interval supremum norm. -/
theorem intervalDomain_supNorm_le_of_pointwise_abs_le
    {f : intervalDomainPoint → ℝ} {K : ℝ}
    (h : ∀ x, |f x| ≤ K) :
    intervalDomain.supNorm f ≤ K := by
  unfold intervalDomain intervalDomainSupNorm
  let x₀ : intervalDomainPoint := ⟨0, ⟨by norm_num, by norm_num⟩⟩
  have hne : (Set.range fun x : intervalDomainPoint => |f x|).Nonempty :=
    ⟨|f x₀|, Set.mem_range_self x₀⟩
  exact csSup_le hne (by
    rintro _ ⟨x, rfl⟩
    exact h x)
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology Interval
namespace Chemotaxis.Paper3
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem entropyLpTest_one {U : ℝ} (hU : 0 < U) :
    |U| ^ ((1 : ℝ) - 2) * U = 1 := by
  rw [abs_of_pos hU]
  norm_num [Real.rpow_neg_one]
  exact inv_mul_cancel₀ hU.ne'
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem entropyLpTest_zero {U : ℝ} (hU : 0 < U) :
    |U| ^ ((0 : ℝ) - 2) * U = 1 / U := by
  rw [abs_of_pos hU]
  norm_num
  field_simp [hU.ne']
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The two logistic tests combine to the exact theta dissipation when the
reference constant is a positive equilibrium. -/
theorem intervalDomain_entropyLogistic_one_sub_zero
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : Chemotaxis.Paper2.IsPaper2ClassicalSolution
      intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (heq : Paper3ConstantEquilibrium p uStar vStar) :
    intervalDomainLpLogisticIntegral p 1 u t -
        uStar * intervalDomainLpLogisticIntegral p 0 u t =
      -p.b * chemotaxisThetaDissipation intervalDomain uStar p.α (u t) := by
  have haeq : p.a = p.b * uStar ^ p.α := by
    have := heq.reaction_eq_zero
    rcases mul_eq_zero.mp this with hzero | hzero
    · exact False.elim (heq.u_pos.ne' hzero)
    · exact sub_eq_zero.mp hzero
  have hOneInt :=
    Chemotaxis.Paper2.IntervalDomainM.lift_lp_logistic_intervalIntegrable
      (pExp := (1 : ℝ)) hsol ht0 htT
  have hZeroInt :=
    Chemotaxis.Paper2.IntervalDomainM.lift_lp_logistic_intervalIntegrable
      (pExp := (0 : ℝ)) hsol ht0 htT
  let U : ℝ → ℝ := intervalDomainLift (u t)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hUcont : ContinuousOn U (Set.Icc (0 : ℝ) 1) := by
    simpa [U] using
      Chemotaxis.Paper2.IntervalDomainM.solution_lift_continuousOn_Icc hsol ht
  have hUpos : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < U y := by
    intro y hy
    simpa [U] using
      Chemotaxis.Paper2.IntervalDomainM.solution_lift_pos_Icc hsol ht y hy
  have hthetaCont : ContinuousOn
      (fun y => (U y - uStar) * (U y ^ p.α - uStar ^ p.α))
      (Set.Icc (0 : ℝ) 1) :=
    (hUcont.sub continuousOn_const).mul
      ((hUcont.rpow_const
        (fun y hy => Or.inl (ne_of_gt (hUpos y hy)))).sub continuousOn_const)
  have hthetaInt : IntervalIntegrable
      (fun y => (U y - uStar) * (U y ^ p.α - uStar ^ p.α))
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hthetaCont
  unfold intervalDomainLpLogisticIntegral chemotaxisThetaDissipation
  change (∫ y in (0 : ℝ)..1,
      intervalDomainLift (fun x =>
        intervalDomainLpDiffusionTest 1 u t x *
          (u t x * (p.a - p.b * u t x ^ p.α))) y) -
      uStar * (∫ y in (0 : ℝ)..1,
        intervalDomainLift (fun x =>
          intervalDomainLpDiffusionTest 0 u t x *
            (u t x * (p.a - p.b * u t x ^ p.α))) y) =
    -p.b * (∫ y in (0 : ℝ)..1,
      intervalDomainLift (fun x =>
        (u t x - uStar) * (u t x ^ p.α - uStar ^ p.α)) y)
  rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_sub hOneInt (hZeroInt.const_mul uStar)]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le zero_le_one] at hy
  simp only [intervalDomainLift, hy, dif_pos, intervalDomainLpDiffusionTest]
  have huPos : 0 < u t ⟨y, hy⟩ :=
    Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht0 htT ⟨y, hy⟩
  rw [entropyLpTest_one huPos, entropyLpTest_zero huPos, haeq]
  field_simp [huPos.ne']
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Exact entropy-production identity on one positive classical slice. -/
theorem intervalDomain_entropySlope_identity
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hm : p.m = 1)
    (hsol : Chemotaxis.Paper2.IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (heq : Paper3ConstantEquilibrium p uStar vStar) :
    intervalDomain.integral (fun x =>
        (1 - uStar / u t x) * intervalDomain.timeDeriv u t x) =
      -uStar * intervalDomainLpWeightedGradientDissipation 0 u t +
        p.χ₀ * uStar *
          Chemotaxis.Paper2.IntervalDomainM.lpSignedCrossIntegralM p 0 u v t -
        p.b * chemotaxisThetaDissipation intervalDomain uStar p.α (u t) := by
  let hsolM := isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one p hm hsol
  have htime := intervalDomain_entropyTimeTerm_eq_lp_one_sub_zero
    hsol ht0 htT (uStar := uStar)
  have hpde1 := Chemotaxis.Paper2.IntervalDomainM.pdeIntegral
    (pExp := (1 : ℝ)) hsolM ht0 htT
  have hpde0 := Chemotaxis.Paper2.IntervalDomainM.pdeIntegral
    (pExp := (0 : ℝ)) hsolM ht0 htT
  have hdiff1 := Chemotaxis.Paper2.IntervalDomainM.diffusion_ibp
    (pExp := (1 : ℝ)) hsolM ht0 htT
  have hdiff0 := Chemotaxis.Paper2.IntervalDomainM.diffusion_ibp
    (pExp := (0 : ℝ)) hsolM ht0 htT
  have hdiss1 := Chemotaxis.Paper2.IntervalDomainM.diffusion_dissipation_eq
    (pExp := (1 : ℝ)) hsolM ht0 htT
  have hdiss0 := Chemotaxis.Paper2.IntervalDomainM.diffusion_dissipation_eq
    (pExp := (0 : ℝ)) hsolM ht0 htT
  have hchem1 := Chemotaxis.Paper2.IntervalDomainM.chemotaxis_ibp
    (pExp := (1 : ℝ)) hsolM ht0 htT
  have hchem0 := Chemotaxis.Paper2.IntervalDomainM.chemotaxis_ibp
    (pExp := (0 : ℝ)) hsolM ht0 htT
  have hneuR : intervalDomain.normalDeriv (u t) intervalDomainRightEndpoint = 0 :=
    (hsolM.2.2.2.2.2.2 t intervalDomainRightEndpoint ht0 htT
      Chemotaxis.Paper2.IntervalDomainM.rightEndpoint_mem_boundaryM).1
  have hneuL : intervalDomain.normalDeriv (u t) intervalDomainLeftEndpoint = 0 :=
    (hsolM.2.2.2.2.2.2 t intervalDomainLeftEndpoint ht0 htT
      Chemotaxis.Paper2.IntervalDomainM.leftEndpoint_mem_boundaryM).1
  have hboundary (q : ℝ) : intervalDomainNeumannBoundaryTerm
      (intervalDomainLpDiffusionTest q u t) (u t) = 0 :=
    intervalDomain_neumannBoundaryTerm_eq_zero _ _ hneuR hneuL
  have hlog := intervalDomain_entropyLogistic_one_sub_zero
    hsolM ht0 htT heq
  rw [htime, hpde1, hpde0, hdiff1, hdiff0,
    hboundary 1, hboundary 0, zero_sub, hdiss1, hdiss0]
  have hchem1' :
      -p.χ₀ * Chemotaxis.Paper2.IntervalDomainM.lpChemotaxisIntegralM
          p 1 u v t = 0 := by
    simpa using hchem1
  have hchem0' :
      -p.χ₀ * Chemotaxis.Paper2.IntervalDomainM.lpChemotaxisIntegralM
          p 0 u v t =
        -p.χ₀ * Chemotaxis.Paper2.IntervalDomainM.lpSignedCrossIntegralM
          p 0 u v t := by
    simpa using hchem0
  let C1 := Chemotaxis.Paper2.IntervalDomainM.lpChemotaxisIntegralM p 1 u v t
  let C0 := Chemotaxis.Paper2.IntervalDomainM.lpChemotaxisIntegralM p 0 u v t
  let X0 := Chemotaxis.Paper2.IntervalDomainM.lpSignedCrossIntegralM p 0 u v t
  let L1 := intervalDomainLpLogisticIntegral p 1 u t
  let L0 := intervalDomainLpLogisticIntegral p 0 u t
  let G1 := intervalDomainLpWeightedGradientDissipation 1 u t
  let G0 := intervalDomainLpWeightedGradientDissipation 0 u t
  change
    -((1 - 1) * G1) - p.χ₀ * C1 + L1 -
        uStar * (0 - (0 - 1) * G0 - p.χ₀ * C0 + L0) =
      -uStar * G0 + p.χ₀ * uStar * X0 -
        p.b * chemotaxisThetaDissipation intervalDomain uStar p.α (u t)
  have hc1 : -p.χ₀ * C1 = 0 := by simpa [C1] using hchem1'
  have hc0 : -p.χ₀ * C0 = -p.χ₀ * X0 := by
    simpa [C0, X0] using hchem0'
  have hlog' : L1 - uStar * L0 =
      -p.b * chemotaxisThetaDissipation intervalDomain uStar p.α (u t) := by
    simpa [L1, L0] using hlog
  calc
    -((1 - 1) * G1) - p.χ₀ * C1 + L1 -
          uStar * (0 - (0 - 1) * G0 - p.χ₀ * C0 + L0) =
        (-p.χ₀ * C1) + (L1 - uStar * L0) - uStar * G0 -
          uStar * (-p.χ₀ * C0) := by ring
    _ = -uStar * G0 + p.χ₀ * uStar * X0 -
          p.b * chemotaxisThetaDissipation intervalDomain uStar p.α (u t) := by
      rw [hc1, hc0, hlog']
      ring
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology Interval
namespace Chemotaxis.Paper3
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- At exponent zero, the weighted gradient dissipation is the lifted
`u^{-2}|u_x|^2` integral. -/
theorem intervalDomain_lpGradient_zero_eq_integral
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : Chemotaxis.Paper2.IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomainLpWeightedGradientDissipation 0 u t =
      ∫ y in (0 : ℝ)..1,
        (intervalDomainLift (u t) y) ^ (-2 : ℝ) *
          (deriv (intervalDomainLift (u t)) y) ^ 2 := by
  have _ := hsol
  have _ := ht0
  have _ := htT
  unfold intervalDomainLpWeightedGradientDissipation
  change intervalDomainIntegral _ = _
  unfold intervalDomainIntegral
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le zero_le_one] at hy
  simp [intervalDomain, intervalDomainGradNorm, intervalDomainLift, hy, sq_abs]
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Filter Topology Set
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The entropy functional of every positive bounded global orbit has the
proved classical derivative at every positive time. -/
theorem intervalDomain_strong1Entropy_hasDerivAt
    (p : CM2Params) {uStar vStar : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomain p u v) :
    ∀ t, 0 < t →
      HasDerivAt
        (fun s => chemotaxisEntropyFunctional intervalDomain 1 uStar u s)
        (intervalDomain.integral (fun x =>
          (1 - uStar / u t x) * intervalDomain.timeDeriv u t x)) t := by
  intro t ht
  have hT : 0 < t + 1 := by linarith
  exact intervalDomain_entropy_hasDerivAt
    (huv.classical (t + 1) hT) heq.u_pos ⟨ht, by linarith⟩
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open Filter Topology Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A positive time translate of a global interval solution is again global. -/
theorem intervalDomain_globalClassicalSolution_timeShift
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal :
      IsPaper2GlobalClassicalSolution intervalDomain p u v)
    {tau : ℝ} (htau : 0 < tau) :
    IsPaper2GlobalClassicalSolution intervalDomain p
      (fun t x => u (t + tau) x) (fun t x => v (t + tau) x) := by
  intro T hT
  have hsum : 0 < T + tau := by linarith
  have hsol := hglobal (T + tau) hsum
  have hshift := TimeShift.classicalSolution_timeShift
    TimeShift.regularityTimeShiftWorks hsol htau (by linarith)
  simpa only [add_sub_cancel_right] using hshift
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Filter Topology Set
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The concrete interval supremum norm is nonnegative, without a separate
boundedness premise. -/
theorem intervalDomain_supNorm_nonneg
    (f : intervalDomainPoint → ℝ) :
    0 ≤ intervalDomain.supNorm f := by
  unfold intervalDomain intervalDomainSupNorm
  apply Real.sSup_nonneg
  intro y hy
  rcases hy with ⟨x, rfl⟩
  exact abs_nonneg _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- An eventual exponential bound in the concrete physical `C¹` gauge implies
uniform convergence of the `u` component in the primitive sup norm. -/
theorem intervalDomain_uniformConvergesInSup_of_eventualExponentialC1
    {u v : ℝ → intervalDomainPoint → ℝ}
    {uStar vStar C rate t₀ : ℝ}
    (hrate : 0 < rate)
    (hbound : EventualExponentialC1ConvergenceWith
      intervalDomain intervalDomainSectorialStabilityNorms
        u v uStar vStar C rate t₀) :
    UniformConvergesInSup intervalDomain u uStar := by
  have hnonneg : ∀ᶠ t : ℝ in atTop,
      0 ≤ intervalDomain.supNorm (fun x => u t x - uStar) :=
    Filter.Eventually.of_forall fun t => intervalDomain_supNorm_nonneg _
  have hupper : ∀ᶠ t : ℝ in atTop,
      intervalDomain.supNorm (fun x => u t x - uStar) ≤
        C * Real.exp (-rate * t) := by
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have hb : intervalDomainSectorialC1Distance (fun x => u t x) (fun _ => uStar) +
        intervalDomainSectorialC1Distance (fun x => v t x) (fun _ => vStar) ≤
        C * Real.exp (-rate * t) := hbound t ht
    unfold intervalDomainSectorialC1Distance at hb
    have huGrad : 0 ≤ intervalDomain.supNorm
        (fun x => intervalDomain.gradNorm (fun y => u t y - uStar) x) :=
      intervalDomain_supNorm_nonneg _
    have hvValue : 0 ≤ intervalDomain.supNorm (fun x => v t x - vStar) :=
      intervalDomain_supNorm_nonneg _
    have hvGrad : 0 ≤ intervalDomain.supNorm
        (fun x => intervalDomain.gradNorm (fun y => v t y - vStar) x) :=
      intervalDomain_supNorm_nonneg _
    linarith
  have hmul : Tendsto (fun t : ℝ => rate * t) atTop atTop :=
    (Filter.tendsto_id.atTop_mul_const hrate).congr
      (fun t => mul_comm t rate)
  have hneg : Tendsto (fun t : ℝ => -(rate * t)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hmul
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(rate * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hright : Tendsto
      (fun t : ℝ => C * Real.exp (-rate * t)) atTop (𝓝 0) := by
    convert tendsto_const_nhds.mul hexp using 1
    · ext t
      ring_nf
    · simp
  exact squeeze_zero' hnonneg hupper hright
end
end Chemotaxis.Paper3
end

section
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainM
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The critical threshold supplies a seed exponent and an orbit-independent
eventual `L^p` bound on every physical-mass bounded global orbit. -/
theorem exists_minimal_eventual_lp_power_bound
    (p : CM2Params) {uStar : ℝ}
    (hm : p.m = 1) (ha0 : p.a = 0) (hb0 : p.b = 0)
    (hbeta : 1 ≤ p.β) (hchi : 0 < p.χ₀)
    (hthreshold : p.χ₀ < chiBeta p) (huStar : 0 < uStar) :
    ∃ pExp C : ℝ,
      max 1 (p.γ * (p.N : ℝ) / 2) < pExp ∧ 0 ≤ C ∧
      ∀ (u v : ℝ → intervalDomainPoint → ℝ),
        PositiveGlobalBoundedSolution intervalDomain p u v →
        HasEquilibriumMassOnPositiveTimes intervalDomain u uStar →
        ∀ᶠ t : ℝ in atTop,
          intervalDomain.integral (fun x => (u t x) ^ pExp) ≤ C := by
  obtain ⟨pExp, hpLower, hpUpper⟩ :=
    exists_critical_seed_exponent p hbeta hchi hthreshold
  have hp : 1 < pExp := lt_of_le_of_lt (le_max_left _ _) hpLower
  have hp0 : 0 < pExp := lt_trans zero_lt_one hp
  have hupper : p.χ₀ < (2 * p.β - 1) / pExp := by
    rw [lt_div_iff₀ hp0]
    have hmul := (lt_div_iff₀ hchi).mp hpUpper
    nlinarith
  obtain ⟨K, hK, hdamp⟩ := exists_minimal_critical_lp_damping_constant
    p hm ha0 hb0 hbeta hchi hp hupper huStar
  refine ⟨pExp, K + 1, hpLower, by linarith, ?_⟩
  intro u v huv hmass
  have hglobalM : IsPaper2GlobalClassicalSolution intervalDomainM p u v :=
    isPaper2GlobalClassicalSolution_intervalDomainM_of_m_eq_one p hm huv.1
  have hderiv : ∀ t, 0 < t →
      HasDerivAt (fun τ => intervalDomainLpEnergy pExp u τ)
        (deriv (fun τ => intervalDomainLpEnergy pExp u τ) t) t := by
    intro t ht
    let T : ℝ := t + 1
    have hT : 0 < T := by dsimp [T]; linarith
    have htT : t < T := by dsimp [T]; linarith
    exact lpEnergy_hasDerivAt_of_solution (hglobalM.classical hT) ht htT
  have hev := eventually_le_add_one_of_linear_damping hp0 hderiv
    (hdamp u v huv hmass)
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with t ht hTpos
  let H : ℝ := t + 1
  have hH : 0 < H := by dsimp [H]; linarith
  have htH : t < H := by dsimp [H]; linarith
  have heq : intervalDomainLpEnergy pExp u t =
      ∫ x in (0 : ℝ)..1, intervalDomainLift (u t) x ^ pExp :=
    lpEnergy_eq_lift_power_of_solution
      (q := pExp) (hglobalM.classical hH) hTpos htH
  have hdomain : intervalDomain.integral (fun x => (u t x) ^ pExp) =
      intervalDomainLpEnergy pExp u t := by
    rw [heq]
    exact intervalDomain_integral_rpow_eq_lift_integral
  rw [hdomain]
  exact ht
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open MeasureTheory Set
open scoped Topology Interval
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainEnergyStep
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Ordinary elliptic Neumann gradient estimate, obtained by specializing the
proved weighted multiplier to exponent zero. -/
theorem intervalDomain_unweightedElliptic_gradient_estimate_of_classical
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (heq : Paper3ConstantEquilibrium p uStar vStar) :
    (∫ x in (0 : ℝ)..1,
        (deriv (intervalDomainLift (v t)) x) ^ 2) ≤
      p.ν ^ 2 / (4 * p.μ) *
        (∫ x in (0 : ℝ)..1,
          (intervalDomainLift (u t) x ^ p.γ - uStar ^ p.γ) ^ 2) := by
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let V : ℝ → ℝ := intervalDomainLift (v t)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hUcont : ContinuousOn U (Set.Icc (0 : ℝ) 1) := by
    simpa [U] using
      Chemotaxis.Paper2.IntervalDomainM.solution_lift_continuousOn_Icc hsol ht
  have hUpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < U x := by
    intro x hx
    simpa [U] using
      Chemotaxis.Paper2.IntervalDomainM.solution_lift_pos_Icc hsol ht x hx
  have hV2 : ContDiffOn ℝ 2 V (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.1
  have hdVcont : ContinuousOn (deriv V) (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using
      Chemotaxis.Paper2.IntervalDomainM.deriv_v_continuousOn_Icc hsol ht0 htT
  have hVnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ V x := by
    intro x hx
    simpa [V, intervalDomainLift, hx] using
      hsol.v_nonneg (x := (⟨x, hx⟩ : intervalDomainPoint)) ht0 htT
  have hVxx : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv V) x = p.μ * V x - p.ν * U x ^ p.γ := by
    intro x hx
    simpa [V, U] using
      Chemotaxis.Paper2.IntervalDomainM.v_xx_eq_reaction_lift
        hsol ht0 htT hx.1 hx.2
  have hNeu0 : deriv V 0 = 0 := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.2.1
  have hNeu1 : deriv V 1 = 0 := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.2.2
  have hstatic := interval_entropyElliptic_gradient_estimate
    p.hμ p.hν (show (0 : ℝ) ≤ 0 by norm_num) p.hγ
    heq.u_pos heq.v_nonneg hUcont hUpos hV2 hdVcont hVnonneg
    hVxx hNeu0 hNeu1 heq.elliptic_relation
  simpa [U, V, betaTilde_eq_zero_of_beta_le_half
      (show (0 : ℝ) ≤ 1 / 2 by norm_num), Real.rpow_zero] using hstatic
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A pointwise signal floor converts the weighted gradient into the ordinary
gradient with the sharp constant floor weight. -/
theorem intervalDomain_weightedGradient_le_of_signalFloor
    {p : CM2Params} {T t floor : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hfloor : 0 ≤ floor)
    (hVfloor : ∀ x : intervalDomainPoint, floor ≤ v t x) :
    (∫ x in (0 : ℝ)..1,
        (deriv (intervalDomainLift (v t)) x) ^ 2 *
          (1 + intervalDomainLift (v t) x) ^ (-2 * p.β)) ≤
      (1 + floor) ^ (-2 * p.β) *
        (∫ x in (0 : ℝ)..1,
          (deriv (intervalDomainLift (v t)) x) ^ 2) := by
  let V : ℝ → ℝ := intervalDomainLift (v t)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hV2 : ContDiffOn ℝ 2 V (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.1
  have hdVcont : ContinuousOn (deriv V) (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using
      Chemotaxis.Paper2.IntervalDomainM.deriv_v_continuousOn_Icc hsol ht0 htT
  have hVcont : ContinuousOn V (Set.Icc (0 : ℝ) 1) := hV2.continuousOn
  have hVnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ V x := by
    intro x hx
    simpa [V, intervalDomainLift, hx] using
      hsol.v_nonneg (x := (⟨x, hx⟩ : intervalDomainPoint)) ht0 htT
  have hbase : 0 < 1 + floor := by linarith
  have hweightCont : ContinuousOn
      (fun x => (deriv V x) ^ 2 * (1 + V x) ^ (-2 * p.β))
      (Set.Icc (0 : ℝ) 1) :=
    (hdVcont.pow 2).mul
      ((continuousOn_const.add hVcont).rpow_const
        (fun x hx => Or.inl (by
          simpa only [Pi.add_apply] using
            (ne_of_gt (show 0 < 1 + V x by linarith [hVnonneg x hx])))))
  have hgradCont : ContinuousOn (fun x => (deriv V x) ^ 2)
      (Set.Icc (0 : ℝ) 1) := hdVcont.pow 2
  have hweightInt : IntervalIntegrable
      (fun x => (deriv V x) ^ 2 * (1 + V x) ^ (-2 * p.β))
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hweightCont
  have hgradInt : IntervalIntegrable (fun x => (deriv V x) ^ 2)
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hgradCont
  calc
    (∫ x in (0 : ℝ)..1,
        (deriv V x) ^ 2 * (1 + V x) ^ (-2 * p.β)) ≤
      ∫ x in (0 : ℝ)..1,
        (1 + floor) ^ (-2 * p.β) * (deriv V x) ^ 2 := by
      exact intervalIntegral.integral_mono_on (by norm_num) hweightInt
        (hgradInt.const_mul ((1 + floor) ^ (-2 * p.β)))
        (fun x hx => by
          have hxval : floor ≤ V x := by
            simpa [V, intervalDomainLift, hx] using
              hVfloor (⟨x, hx⟩ : intervalDomainPoint)
          have hw := Real.rpow_le_rpow_of_nonpos hbase
            (by linarith : 1 + floor ≤ 1 + V x)
            (by nlinarith [p.hβ] : -2 * p.β ≤ 0)
          nlinarith [mul_le_mul_of_nonneg_left hw (sq_nonneg (deriv V x))])
    _ = (1 + floor) ^ (-2 * p.β) *
          (∫ x in (0 : ℝ)..1, (deriv V x) ^ 2) := by
      rw [intervalIntegral.integral_const_mul]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Combined persistent-weight and ordinary elliptic estimate. -/
theorem intervalDomain_persistentWeightedElliptic_gradient_estimate
    {p : CM2Params} {T t uStar vStar floor : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hfloor : 0 ≤ floor)
    (hVfloor : ∀ x : intervalDomainPoint, floor ≤ v t x) :
    (∫ x in (0 : ℝ)..1,
        (deriv (intervalDomainLift (v t)) x) ^ 2 *
          (1 + intervalDomainLift (v t) x) ^ (-2 * p.β)) ≤
      p.ν ^ 2 / (4 * p.μ * (1 + floor) ^ (2 * p.β)) *
        (∫ x in (0 : ℝ)..1,
          (intervalDomainLift (u t) x ^ p.γ - uStar ^ p.γ) ^ 2) := by
  have hw := intervalDomain_weightedGradient_le_of_signalFloor
    hsol ht0 htT hfloor hVfloor
  have hell := intervalDomain_unweightedElliptic_gradient_estimate_of_classical
    hsol ht0 htT heq
  have hweightNonneg : 0 ≤ (1 + floor) ^ (-2 * p.β) :=
    Real.rpow_nonneg (by linarith : 0 ≤ 1 + floor) _
  have hscaled := mul_le_mul_of_nonneg_left hell hweightNonneg
  calc
    _ ≤ (1 + floor) ^ (-2 * p.β) *
          (∫ x in (0 : ℝ)..1,
            (deriv (intervalDomainLift (v t)) x) ^ 2) := hw
    _ ≤ (1 + floor) ^ (-2 * p.β) *
          (p.ν ^ 2 / (4 * p.μ) *
            (∫ x in (0 : ℝ)..1,
              (intervalDomainLift (u t) x ^ p.γ - uStar ^ p.γ) ^ 2)) := hscaled
    _ = p.ν ^ 2 / (4 * p.μ * (1 + floor) ^ (2 * p.β)) *
          (∫ x in (0 : ℝ)..1,
            (intervalDomainLift (u t) x ^ p.γ - uStar ^ p.γ) ^ 2) := by
      have hbase : 0 < 1 + floor := by linarith
      rw [show -2 * p.β = -(2 * p.β) by ring,
        Real.rpow_neg hbase.le]
      field_simp [p.hμ.ne', (Real.rpow_pos_of_pos hbase (2 * p.β)).ne']
end
end Chemotaxis.Paper3
end

section
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The minimal critical threshold produces a power strictly above `γ` and a
positive orbit-independent eventual bound at that power. -/
theorem exists_minimal_eventual_high_lp_power_bound
    (p : CM2Params) {uStar : ℝ}
    (hm : p.m = 1) (ha0 : p.a = 0) (hb0 : p.b = 0)
    (hbeta : 1 ≤ p.β) (hchi : 0 < p.χ₀)
    (hthreshold : p.χ₀ < chiBeta p) (huStar : 0 < uStar) :
    ∃ P C : ℝ, max 1 p.γ < P ∧ 0 < C ∧
      ∀ (u v : ℝ → intervalDomainPoint → ℝ),
        PositiveGlobalBoundedSolution intervalDomain p u v →
        HasEquilibriumMassOnPositiveTimes intervalDomain u uStar →
        ∀ᶠ t : ℝ in atTop,
          intervalDomain.integral (fun x => (u t x) ^ P) ≤ C := by
  obtain ⟨p0, C0, hp0, hC0, hseedEventual⟩ :=
    exists_minimal_eventual_lp_power_bound
      p hm ha0 hb0 hbeta hchi hthreshold huStar
  let P : ℝ := p0 + p.γ
  have hp0one : 1 < p0 := lt_of_le_of_lt (le_max_left _ _) hp0
  have hp0P : p0 ≤ P := by dsimp [P]; linarith [p.hγ]
  have hP : max 1 p.γ < P := by
    apply max_lt
    · dsimp [P]
      linarith [p.hγ]
    · dsimp [P]
      linarith [hp0one]
  obtain ⟨D, hdamp⟩ := exists_uniform_critical_bootstrap_damping
    p hm hbeta hp0 hp0P
  let C : ℝ := max D 0 + 1
  have hC : 0 < C := by dsimp [C]; linarith [le_max_right D 0]
  refine ⟨P, C, hP, hC, ?_⟩
  intro u v huv hmass
  have hseedEv := hseedEventual u v huv hmass
  rcases eventually_atTop.1 hseedEv with ⟨threshold, hthresholdSeed⟩
  let tau : ℝ := max threshold 1
  have htau : 0 < tau :=
    lt_of_lt_of_le zero_lt_one (le_max_right threshold 1)
  have hthresholdTau : threshold ≤ tau := le_max_left _ _
  let us : ℝ → intervalDomainPoint → ℝ := fun t x => u (t + tau) x
  let vs : ℝ → intervalDomainPoint → ℝ := fun t x => v (t + tau) x
  have hshiftGlobal : IsPaper2GlobalClassicalSolution intervalDomain p us vs := by
    exact intervalDomain_globalClassicalSolution_timeShift huv.1 htau
  have hshiftGlobalM : IsPaper2GlobalClassicalSolution intervalDomainM p us vs :=
    isPaper2GlobalClassicalSolution_intervalDomainM_of_m_eq_one
      p hm hshiftGlobal
  have hseedShift : ∀ s, 0 < s →
      intervalDomainM.integral (fun x => (us s x) ^ p0) ≤ C0 := by
    intro s hs
    have horig : threshold ≤ s + tau := by linarith
    simpa [us, intervalDomainM, intervalDomain] using
      hthresholdSeed (s + tau) horig
  have hdampShift : ∀ s, 0 < s →
      (1 / P) * deriv (fun r => intervalDomainLpEnergy P us r) s +
        intervalDomainLpEnergy P us s ≤ max D 0 := by
    intro s hs
    exact (hdamp us vs hshiftGlobalM hseedShift s hs).trans
      (le_max_left D 0)
  have hPpos : 0 < P := lt_trans zero_lt_one
    (lt_of_le_of_lt (le_max_left _ _) hP)
  have hderiv : ∀ s, 0 < s →
      HasDerivAt (fun r => intervalDomainLpEnergy P us r)
        (deriv (fun r => intervalDomainLpEnergy P us r) s) s := by
    intro s hs
    let H : ℝ := s + 1
    have hH : 0 < H := by dsimp [H]; linarith
    have hsH : s < H := by dsimp [H]; linarith
    exact lpEnergy_hasDerivAt_of_solution
      (q := P) (hshiftGlobalM.classical hH) hs hsH
  have henergyEv := eventually_le_add_one_of_linear_damping
    hPpos hderiv hdampShift
  have hpowerShift : ∀ᶠ s : ℝ in atTop,
      intervalDomain.integral (fun x => (us s x) ^ P) ≤ C := by
    filter_upwards [henergyEv, eventually_gt_atTop (0 : ℝ)] with s hs hspos
    let H : ℝ := s + 1
    have hH : 0 < H := by dsimp [H]; linarith
    have hsH : s < H := by dsimp [H]; linarith
    have heq : intervalDomainLpEnergy P us s =
        ∫ x in (0 : ℝ)..1, intervalDomainLift (us s) x ^ P :=
      lpEnergy_eq_lift_power_of_solution
        (q := P) (hshiftGlobalM.classical hH) hspos hsH
    have hdomain : intervalDomain.integral (fun x => (us s x) ^ P) =
        intervalDomainLpEnergy P us s := by
      rw [heq]
      exact intervalDomain_integral_rpow_eq_lift_integral
    simpa [C, hdomain] using hs
  rcases eventually_atTop.1 hpowerShift with ⟨shiftThreshold, hshiftThreshold⟩
  apply eventually_atTop.2
  refine ⟨shiftThreshold + tau, ?_⟩
  intro t ht
  let s : ℝ := t - tau
  have hs : shiftThreshold ≤ s := by dsimp [s]; linarith
  have hbound := hshiftThreshold s hs
  have htime : s + tau = t := by dsimp [s]; ring
  simpa [us, htime] using hbound
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Filter Topology Set
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Late-slice version of the nonnegative-energy argument: the dissipation
inequality is only required from the supplied starting time onward. -/
theorem exists_late_dissipation_lt_of_nonnegative_energy_on_Ici
    {E D slope : ℝ → ℝ} {c T q : ℝ}
    (hc : 0 < c) (hT : 0 < T) (hq : 0 < q)
    (hE : ∀ t, 0 < t → 0 ≤ E t)
    (hderiv : ∀ t, 0 < t → HasDerivAt E (slope t) t)
    (hdiss : ∀ t, T ≤ t → slope t ≤ -c * D t) :
    ∃ t, T ≤ t ∧ D t < q := by
  by_contra hsmall
  push Not at hsmall
  have hcq : 0 < c * q := mul_pos hc hq
  let L : ℝ := E T / (c * q) + 1
  let b : ℝ := T + L
  let F : ℝ → ℝ := fun t => E t + c * q * t
  have hET : 0 ≤ E T := hE T hT
  have hL : 0 < L := by
    dsimp [L]
    have : 0 ≤ E T / (c * q) := div_nonneg hET hcq.le
    linarith
  have hTb : T ≤ b := by dsimp [b]; linarith
  have hb : 0 < b := lt_of_lt_of_le hT hTb
  have hFderiv : ∀ t, 0 < t → HasDerivAt F (slope t + c * q) t := by
    intro t ht
    have hlin : HasDerivAt (fun s : ℝ => c * q * s) (c * q) t := by
      simpa using (hasDerivAt_id t).const_mul (c * q)
    exact (hderiv t ht).add hlin
  have hFcont : ContinuousOn F (Set.Icc T b) := by
    intro t ht
    exact (hFderiv t (lt_of_lt_of_le hT ht.1)).continuousAt.continuousWithinAt
  have hFdiff : DifferentiableOn ℝ F (Set.Ioo T b) := by
    intro t ht
    exact (hFderiv t (lt_trans hT ht.1)).differentiableAt.differentiableWithinAt
  have hFderiv_nonpos : ∀ t ∈ interior (Set.Icc T b), deriv F t ≤ 0 := by
    intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 < t := lt_trans hT ht.1
    rw [(hFderiv t ht0).deriv]
    have hD : q ≤ D t := hsmall t ht.1.le
    have hcD : c * q ≤ c * D t := mul_le_mul_of_nonneg_left hD hc.le
    linarith [hdiss t ht.1.le]
  have hanti : AntitoneOn F (Set.Icc T b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hFcont
    · rw [interior_Icc]
      exact hFdiff
    · exact hFderiv_nonpos
  have hFb : F b ≤ F T :=
    hanti (Set.left_mem_Icc.mpr hTb) (Set.right_mem_Icc.mpr hTb) hTb
  have hcancel : c * q * (E T / (c * q)) = E T := by
    field_simp [hcq.ne']
  have hEb : E b ≤ -(c * q) := by
    dsimp [F, b, L] at hFb
    nlinarith [hcancel]
  exact (not_lt_of_ge (hE b hb))
    (lt_of_le_of_lt hEb (neg_neg_of_pos hcq))
end
end Chemotaxis.Paper3
end

section
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainRestartedLpLinf
open Chemotaxis.Paper2.IntervalDomainRestartedLpLinfConstruction
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Under the critical small-sensitivity condition, a physical-mass minimal
orbit eventually satisfies one supremum bound chosen before the orbit. -/
theorem exists_minimal_eventual_uniform_upper_bound
    (p : CM2Params) {uStar : ℝ}
    (hm : p.m = 1) (ha0 : p.a = 0) (hb0 : p.b = 0)
    (hbeta : 1 ≤ p.β) (hchi : 0 < p.χ₀)
    (hthreshold : p.χ₀ < chiBeta p) (huStar : 0 < uStar) :
    ∃ uBar > 0,
      ∀ (u v : ℝ → intervalDomainPoint → ℝ),
        PositiveGlobalBoundedSolution intervalDomain p u v →
        HasEquilibriumMassOnPositiveTimes intervalDomain u uStar →
        ∀ᶠ t : ℝ in atTop, intervalDomain.supNorm (u t) ≤ uBar := by
  obtain ⟨P, C, hP, hC, hpowerEventual⟩ :=
    exists_minimal_eventual_high_lp_power_bound
      p hm ha0 hb0 hbeta hchi hthreshold huStar
  have hPone : 1 < P := lt_of_le_of_lt (le_max_left _ _) hP
  have hγP : p.γ ≤ P :=
    (le_max_right (1 : ℝ) p.γ).trans (le_of_lt hP)
  let w : ℝ := 1 / 2
  have hw : 0 < w := by norm_num [w]
  have hw1 : w ≤ 1 := by norm_num [w]
  let R : ℝ :=
    (fullHeatShortConstant * w ^ (-(1 / 2 : ℝ))) ^ (1 / P) *
        (C + 1) ^ (1 / P) +
      |p.χ₀| *
        (conjugateLpLinftyConstant P *
          ((2 * p.ν * (C + 1)) * (C + 1) ^ (1 / P)) *
          (w ^ (1 - conjugateLpLinftyTheta P) /
            (1 - conjugateLpLinftyTheta P))) +
      p.a * fullHeatShortConstant ^ (1 / P) * (C + 1) ^ (1 / P) *
        (w ^ (1 - 1 / (2 * P)) / (1 - 1 / (2 * P)))
  let uBar : ℝ := max 1 R
  have huBar : 0 < uBar :=
    lt_of_lt_of_le zero_lt_one (le_max_left 1 R)
  refine ⟨uBar, huBar, ?_⟩
  intro u v huv hmass
  have hpowerEv := hpowerEventual u v huv hmass
  rcases eventually_atTop.1 hpowerEv with ⟨threshold, hthreshold⟩
  let tau : ℝ := max threshold 1
  have htau : 0 < tau :=
    lt_of_lt_of_le zero_lt_one (le_max_right threshold 1)
  have hthresholdTau : threshold ≤ tau := le_max_left _ _
  let us : ℝ → intervalDomainPoint → ℝ := fun t x => u (t + tau) x
  let vs : ℝ → intervalDomainPoint → ℝ := fun t x => v (t + tau) x
  have hshiftGlobal : IsPaper2GlobalClassicalSolution intervalDomain p us vs := by
    exact intervalDomain_globalClassicalSolution_timeShift huv.1 htau
  have hshiftGlobalM : IsPaper2GlobalClassicalSolution intervalDomainM p us vs :=
    isPaper2GlobalClassicalSolution_intervalDomainM_of_m_eq_one
      p hm hshiftGlobal
  have hpowerShift : ∀ s, 0 < s →
      intervalDomainM.integral (fun z => (us s z) ^ P) ≤ C := by
    intro s hs
    have horig : threshold ≤ s + tau := by linarith
    simpa [us, intervalDomainM, intervalDomain] using
      hthreshold (s + tau) horig
  have hshiftSup : ∀ s, 2 * w ≤ s → intervalDomainSupNorm (us s) ≤ R := by
    intro s hs
    let T : ℝ := s + 1
    let a : ℝ := s - w
    have hT : 0 < T := by dsimp [T]; linarith [hw]
    have ha : 0 < a := by dsimp [a]; linarith [hw]
    have hahT : a + w < T := by dsimp [a, T]; linarith
    have hsol : IsPaper2ClassicalSolution intervalDomainM p T us vs :=
      hshiftGlobalM.classical hT
    have hpowerT : ∀ r, 0 < r → r < T →
        intervalDomainM.integral (fun z => (us r z) ^ P) ≤ C :=
      fun r hr _ => hpowerShift r hr
    unfold intervalDomainSupNorm
    apply csSup_le
    · let x₀ : intervalDomainPoint := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
      exact ⟨|us s x₀|, ⟨x₀, rfl⟩⟩
    intro y hy
    obtain ⟨x, rfl⟩ := hy
    change |us s x| ≤ R
    have hs0 : 0 < s := lt_of_lt_of_le (by linarith [hw]) hs
    have hsT : s < T := by dsimp [T]; linarith
    rw [abs_of_pos (u_pos hsol hs0 hsT x)]
    have hslice := solutionSlice_le_of_restart_affine_lp
      hsol ha hw.le hahT hm hPone hγP hpowerT hw le_rfl hw1 x.property
    have heq : intervalDomainLift (us (a + w)) x.1 = us s x := by
      dsimp [a]
      simp [intervalDomainLift]
    rw [← heq]
    simpa [R] using hslice
  apply eventually_atTop.2
  refine ⟨2 * w + tau, ?_⟩
  intro t ht
  let s : ℝ := t - tau
  have hs : 2 * w ≤ s := by dsimp [s]; linarith
  have hbound := hshiftSup s hs
  have htime : s + tau = t := by dsimp [s]; ring
  change intervalDomainSupNorm (u t) ≤ uBar
  calc
    intervalDomainSupNorm (u t) = intervalDomainSupNorm (us s) := by
      simp [us, htime]
    _ ≤ R := hbound
    _ ≤ uBar := le_max_right 1 R
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Filter Topology Set
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
attribute [local instance] Chemotaxis.Paper3.intervalDomainEntropyBasinMetricSpace
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Arbitrarily late small theta-dissipation slices force arbitrarily late
entry into every primitive sup neighborhood of the positive equilibrium. -/
theorem intervalDomain_exists_late_supClose_of_thetaDissipation_slices
    (p : CM2Params) (hm : p.m = 1)
    {uStar theta : ℝ} (huStar : 0 < uStar) (htheta : 0 < theta)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomain p u v)
    (hlate : ∀ {T q : ℝ}, 0 < q →
      ∃ t, T ≤ t ∧
        chemotaxisThetaDissipation intervalDomain uStar theta (u t) < q)
    {T eps : ℝ} (heps : 0 < eps) :
    ∃ t, T ≤ t ∧ SupCloseToConstant intervalDomain (u t) uStar eps := by
  obtain ⟨Tlip, G, hG, hlip⟩ :=
    intervalDomain_globalBounded_eventual_lipschitz p hm huv
  obtain ⟨M0, hM0⟩ := huv.bounded.eventually_bound
  rcases eventually_atTop.1 hM0 with ⟨Tbdd, hTbdd⟩
  let K : ℝ := max M0 1
  have hK : 0 ≤ K :=
    le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_right _ _)
  obtain ⟨q, hq, hstatic⟩ :=
    intervalDomain_thetaDissipation_uniform_small_of_integral_small
      huStar htheta hK hG (by linarith : 0 < eps / 2)
  let Tbase : ℝ := max (max Tlip Tbdd) (max T 1)
  obtain ⟨t, htbase, hsmall⟩ := hlate (T := Tbase) hq
  have htTlip : Tlip ≤ t :=
    (le_max_left Tlip Tbdd).trans
      ((le_max_left (max Tlip Tbdd) (max T 1)).trans htbase)
  have htTbdd : Tbdd ≤ t :=
    (le_max_right Tlip Tbdd).trans
      ((le_max_left (max Tlip Tbdd) (max T 1)).trans htbase)
  have htT : T ≤ t :=
    (le_max_left T 1).trans
      ((le_max_right (max Tlip Tbdd) (max T 1)).trans htbase)
  have htPos : 0 < t := lt_of_lt_of_le zero_lt_one
    ((le_max_right T 1).trans
      ((le_max_right (max Tlip Tbdd) (max T 1)).trans htbase))
  have hH : 0 < t + 1 := by linarith
  have hsol := huv.classical (t + 1) hH
  have htMem : t ∈ Set.Ioo (0 : ℝ) (t + 1) := ⟨htPos, by linarith⟩
  have hsolM := isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one p hm hsol
  let ft : C(intervalDomainPoint, ℝ) :=
    ⟨u t, Chemotaxis.Paper2.IntervalDomainM.solutionSlice_continuous hsolM htMem⟩
  have hft_nonneg : ∀ x, 0 ≤ ft x := fun _x =>
    (hsol.u_pos_prime htMem.1 htMem.2).le
  have hft_abs : ∀ x, |ft x| ≤ K := by
    intro x
    have habs := abs_lift_le_supNorm hsol htMem x.2
    have hsup : intervalDomain.supNorm (u t) ≤ K :=
      (hTbdd t htTbdd).trans (le_max_left _ _)
    rw [intervalDomainLift_apply_of_mem _ x.2] at habs
    exact le_trans habs hsup
  have hft_lip : LipschitzWith ⟨G, hG⟩ ft := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hxy := hlip t htTlip x.1 x.2 y.1 y.2
    rw [intervalDomainLift_apply_of_mem _ x.2, intervalDomainLift_apply_of_mem _ y.2] at hxy
    refine le_trans (le_of_eq (Real.dist_eq _ _)) (le_trans hxy (le_of_eq ?_))
    rfl
  have hft_small : intervalDomain.integral
      (fun x => intervalDomainThetaDissipationIntegrand uStar theta (ft x)) < q := by
    simpa [chemotaxisThetaDissipation,
      intervalDomainThetaDissipationIntegrand, ft] using hsmall
  have hpointClose : ∀ x, |ft x - uStar| < eps / 2 :=
    hstatic ft hft_nonneg hft_abs hft_lip hft_small
  have hsup_le : intervalDomain.supNorm (fun x => u t x - uStar) ≤ eps / 2 :=
    intervalDomain_supNorm_le_of_pointwise_abs_le
      (fun x => (hpointClose x).le)
  exact ⟨t, htT, lt_of_le_of_lt hsup_le (by linarith)⟩
end
end Chemotaxis.Paper3
end

section
open Filter MeasureTheory Set Topology
open scoped Topology Interval
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalDomainResolverStrictPos
open Chemotaxis.IntervalResolverPositivity
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.PDE
open Chemotaxis.Paper2
open Chemotaxis.IntervalPicardLimitCoeffConv
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalMinimalSignalLower_pos
    (p : CM2Params) {uStar M : ℝ}
    (huStar : 0 < uStar) (hM : 0 < M) :
    0 < intervalMinimalSignalLower p uStar M := by
  have hmoment : 0 < intervalMinimalPowerMassLower p uStar M := by
    unfold intervalMinimalPowerMassLower
    split_ifs
    · exact mul_pos huStar (Real.rpow_pos_of_pos hM _)
    · exact Real.rpow_pos_of_pos huStar p.γ
  exact mul_pos
    (mul_pos (unitIntervalResolverMassGapConstant_pos p) p.hν) hmoment
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The two concrete constants needed by the minimal stability thresholds are
chosen before the orbit.  Every physical-mass bounded global orbit eventually
obeys both the corresponding `u` upper bound and `v` lower bound. -/
theorem exists_minimal_eventual_upper_and_signal_lower
    (p : CM2Params) {uStar : ℝ}
    (hm : p.m = 1) (ha0 : p.a = 0) (hb0 : p.b = 0)
    (hbeta : 1 ≤ p.β) (hchi : 0 < p.χ₀)
    (hthreshold : p.χ₀ < chiBeta p) (huStar : 0 < uStar) :
    ∃ uBar > 0, ∃ vLower > 0,
      ∀ (u v : ℝ → intervalDomainPoint → ℝ),
        PositiveGlobalBoundedSolution intervalDomain p u v →
        HasEquilibriumMassOnPositiveTimes intervalDomain u uStar →
          (∀ᶠ t : ℝ in atTop, intervalDomain.supNorm (u t) ≤ uBar) ∧
          (∀ᶠ t : ℝ in atTop,
            ∀ x : intervalDomainPoint, vLower ≤ v t x) := by
  obtain ⟨uBar, huBar, hupperAll⟩ :=
    exists_minimal_eventual_uniform_upper_bound
      p hm ha0 hb0 hbeta hchi hthreshold huStar
  let vLower : ℝ := intervalMinimalSignalLower p uStar uBar
  have hvLower : 0 < vLower := by
    simpa [vLower] using intervalMinimalSignalLower_pos p huStar huBar
  refine ⟨uBar, huBar, vLower, hvLower, ?_⟩
  intro u v huv hmass
  have hupperEv := hupperAll u v huv hmass
  refine ⟨hupperEv, ?_⟩
  filter_upwards [hupperEv, eventually_gt_atTop (0 : ℝ)] with t hupperT ht
  let T : ℝ := t + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have htT : t < T := by dsimp [T]; linarith
  have hsol : IsPaper2ClassicalSolution intervalDomain p T u v :=
    huv.1.classical hT
  have htmem : t ∈ Ioo (0 : ℝ) T := ⟨ht, htT⟩
  have hpointUpper : ∀ z : intervalDomainPoint, u t z ≤ uBar := by
    intro z
    have hz :=
      IntervalChiNegH1PhysicalResolverSupBounds.intervalDomainLift_le_supNorm_of_classical
        hsol htmem z.property
    have hz' : u t z ≤ intervalDomain.supNorm (u t) := by
      simpa [intervalDomainLift, z.property] using hz
    exact hz'.trans hupperT
  have hmassT : intervalDomain.integral (u t) = uStar := by
    simpa [HasEquilibriumMassOnPositiveTimes, intervalDomain] using
      hmass t ht
  have hsignal := intervalDomain_solution_signal_lower_of_mass_upper
    p hsol htmem huBar hmassT hpointUpper
  intro x
  have hx := hsignal x.1 x.property
  simpa [vLower, intervalDomainLift, x.property] using hx
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- In the preliminary small-sensitivity regime, the canonical constants are
the output of the genuine interval upper/floor producer. -/
theorem intervalDomainMinimalEventualBoxConstants_spec
    (p : CM2Params) {uStar : ℝ}
    (hm : p.m = 1) (ha0 : p.a = 0) (hb0 : p.b = 0)
    (hbeta : 1 ≤ p.β) (hchi : 0 < p.χ₀)
    (hthreshold : p.χ₀ < chiBeta p) (huStar : 0 < uStar) :
    IntervalDomainMinimalEventualBox p uStar
      (intervalDomainMinimalEventualBoxConstants p uStar).1
      (intervalDomainMinimalEventualBoxConstants p uStar).2 := by
  have hex : ∃ c : ℝ × ℝ,
      IntervalDomainMinimalEventualBox p uStar c.1 c.2 := by
    obtain ⟨uBar, huBar, vLower, hvLower, hbox⟩ :=
      exists_minimal_eventual_upper_and_signal_lower
        p hm ha0 hb0 hbeta hchi hthreshold huStar
    exact ⟨(uBar, vLower), huBar, hvLower, hbox⟩
  rw [intervalDomainMinimalEventualBoxConstants]
  simp only [dif_pos hex]
  exact Classical.choose_spec hex
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open Filter MeasureTheory Set Topology
open scoped Interval Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalFullKernelRegularity
open Chemotaxis.Poincare
open Chemotaxis.IntervalUnderIntegralLeibniz
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Closed-interval continuity of the spatial derivative of the signal slice. -/
theorem intervalDomain_solution_v_deriv_lift_continuousOn_Icc
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    ContinuousOn (deriv (intervalDomainLift (v t))) (Icc (0 : ℝ) 1) := by
  classical
  have hC2 : ContDiffOn ℝ 2 (intervalDomainLift (v t)) (Ioo (0 : ℝ) 1) :=
    (hsol.regularity.1 t ht).2
  have hlimits := (hsol.regularity.2.2.2.1 t ht).2
  have hzero := (hsol.regularity.2.2.2.2.1 t ht).2
  have hinterior :
      ContinuousOn (deriv (intervalDomainLift (v t))) (Ioo (0 : ℝ) 1) :=
    hC2.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [ContinuousWithinAt, hzero.2.1,
      nhdsWithin_Icc_eq_nhdsGE (by norm_num : (0 : ℝ) < 1)]
    have hsplit :
        𝓝[Ici (0 : ℝ)] 0 = 𝓝[Ioi (0 : ℝ)] 0 ⊔ 𝓝[{(0 : ℝ)}] 0 := by
      rw [← nhdsWithin_union, Ioi_union_left]
    rw [hsplit, Filter.tendsto_sup]
    refine ⟨hlimits.1, ?_⟩
    rw [nhdsWithin_singleton]
    have h := tendsto_pure_nhds (deriv (intervalDomainLift (v t))) (0 : ℝ)
    rwa [hzero.2.1] at h
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · rw [ContinuousWithinAt, hzero.2.2,
        nhdsWithin_Icc_eq_nhdsLE (by norm_num : (0 : ℝ) < 1)]
      have hsplit :
          𝓝[Iic (1 : ℝ)] 1 = 𝓝[Iio (1 : ℝ)] 1 ⊔ 𝓝[{(1 : ℝ)}] 1 := by
        rw [← nhdsWithin_union, Iio_union_right]
      rw [hsplit, Filter.tendsto_sup]
      refine ⟨hlimits.2, ?_⟩
      rw [nhdsWithin_singleton]
      have h := tendsto_pure_nhds (deriv (intervalDomainLift (v t))) (1 : ℝ)
      rwa [hzero.2.2] at h
    · exact (hinterior x ⟨hx0, hx1⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds
          (IsOpen.mem_nhds isOpen_Ioo ⟨hx0, hx1⟩))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Interior first- and second-spatial derivatives of a signal slice. -/
theorem intervalDomain_solution_v_lift_hasDerivAt_interior
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {t x : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (intervalDomainLift (v t))
        (deriv (intervalDomainLift (v t)) x) x ∧
      HasDerivAt (deriv (intervalDomainLift (v t)))
        (deriv (fun z => deriv (intervalDomainLift (v t)) z) x) x := by
  have hC2 : ContDiffOn ℝ 2 (intervalDomainLift (v t)) (Ioo (0 : ℝ) 1) :=
    (hsol.regularity.1 t ht).2
  have h1 : DifferentiableAt ℝ (intervalDomainLift (v t)) x :=
    (hC2.differentiableOn (by norm_num)).differentiableAt
      (IsOpen.mem_nhds isOpen_Ioo hx)
  have hC1 : ContDiffOn ℝ 1 (deriv (intervalDomainLift (v t)))
      (Ioo (0 : ℝ) 1) :=
    hC2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have h2 : DifferentiableAt ℝ (deriv (intervalDomainLift (v t))) x :=
    (hC1.differentiableOn (by norm_num)).differentiableAt
      (IsOpen.mem_nhds isOpen_Ioo hx)
  exact ⟨h1.hasDerivAt, h2.hasDerivAt⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The second spatial derivative of a classical signal slice is interval
integrable. -/
theorem intervalDomain_solution_v_lap_lift_intervalIntegrable
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    IntervalIntegrable
      (fun y => deriv (fun z => deriv (intervalDomainLift (v t)) z) y)
      volume 0 1 := by
  classical
  have hCc : ContDiffOn ℝ 2 (intervalDomainLift (v t)) (Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).2.1
  have hCo : ContDiffOn ℝ 2 (intervalDomainLift (v t)) (Ioo (0 : ℝ) 1) :=
    (hsol.regularity.1 t ht).2
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) :=
    uniqueDiffOn_Icc (by norm_num)
  let ddIcc : ℝ → ℝ :=
    derivWithin (derivWithin (intervalDomainLift (v t)) (Icc (0 : ℝ) 1))
      (Icc (0 : ℝ) 1)
  have hC1 : ContDiffOn ℝ 1
      (derivWithin (intervalDomainLift (v t)) (Icc (0 : ℝ) 1))
      (Icc (0 : ℝ) 1) := hCc.derivWithin huniq (by norm_num)
  have hddCont : ContinuousOn ddIcc (Icc (0 : ℝ) 1) :=
    hC1.continuousOn_derivWithin huniq (by norm_num)
  have hddInt : IntervalIntegrable ddIcc volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le zero_le_one] using hddCont
  have heq : EqOn
      (fun y => deriv (fun z => deriv (intervalDomainLift (v t)) z) y)
      ddIcc (Ioo (0 : ℝ) 1) := by
    intro y hy
    have hinner : ∀ z ∈ Ioo (0 : ℝ) 1,
        deriv (intervalDomainLift (v t)) z =
          derivWithin (intervalDomainLift (v t)) (Icc (0 : ℝ) 1) z := by
      intro z hz
      have hd : DifferentiableAt ℝ (intervalDomainLift (v t)) z :=
        (hCo.differentiableOn (by norm_num)).differentiableAt
          (IsOpen.mem_nhds isOpen_Ioo hz)
      rw [hd.derivWithin
        (huniq.uniqueDiffWithinAt (Ioo_subset_Icc_self hz))]
    have hout :
        deriv (fun z => deriv (intervalDomainLift (v t)) z) y =
          deriv (derivWithin (intervalDomainLift (v t)) (Icc (0 : ℝ) 1)) y := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo hy] with z hz
      exact hinner z hz
    have hd : DifferentiableAt ℝ
        (derivWithin (intervalDomainLift (v t)) (Icc (0 : ℝ) 1)) y :=
      (hC1.differentiableOn (by norm_num)).differentiableAt
        (mem_nhds_iff.2
          ⟨Ioo (0 : ℝ) 1, Ioo_subset_Icc_self, isOpen_Ioo, hy⟩)
    change deriv (fun z => deriv (intervalDomainLift (v t)) z) y = ddIcc y
    rw [hout]
    simpa [ddIcc] using (hd.derivWithin
      (huniq.uniqueDiffWithinAt (Ioo_subset_Icc_self hy))).symm
  refine hddInt.congr_ae ?_
  rw [uIoc_of_le zero_le_one]
  refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
  have hnull : volume ({(1 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
  refine (ae_iff).2 (measure_mono_null ?_ hnull)
  intro y hy
  simp only [mem_ofPred_eq] at hy
  push Not at hy
  obtain ⟨hyIoc, hne⟩ := hy
  simp only [mem_singleton_iff]
  by_contra hy1
  exact hne ((heq ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hy1⟩).symm)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Neumann integration by parts between two signal slices. -/
theorem intervalDomain_minimal_signal_cross_ibp
    {p : CM2Params} {T s t vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hs : s ∈ Ioo (0 : ℝ) T) (ht : t ∈ Ioo (0 : ℝ) T) :
    (∫ y in (0 : ℝ)..1,
        (intervalDomainLift (v s) y - vStar) *
          deriv (fun z => deriv (intervalDomainLift (v t)) z) y) =
      -∫ y in (0 : ℝ)..1,
        deriv (intervalDomainLift (v s)) y *
          deriv (intervalDomainLift (v t)) y := by
  let phi : ℝ → ℝ := fun y => intervalDomainLift (v s) y - vStar
  let phi' : ℝ → ℝ := fun y => deriv (intervalDomainLift (v s)) y
  let F : ℝ → ℝ := fun y => deriv (intervalDomainLift (v t)) y
  let F' : ℝ → ℝ :=
    fun y => deriv (fun z => deriv (intervalDomainLift (v t)) z) y
  have hphiCont : ContinuousOn phi (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((hsol.regularity.2.2.2.2.1 s hs).2.1.continuousOn).sub
      continuousOn_const
  have hFCont : ContinuousOn F (uIcc (0 : ℝ) 1) := by
    simpa [uIcc_of_le zero_le_one, F] using
      intervalDomain_solution_v_deriv_lift_continuousOn_Icc hsol ht
  have hphi : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt phi (phi' y) y := by
    intro y hy
    simpa [phi, phi'] using
      (intervalDomain_solution_v_lift_hasDerivAt_interior hsol hs hy).1.sub_const vStar
  have hF : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' y) y := by
    intro y hy
    simpa [F, F'] using
      (intervalDomain_solution_v_lift_hasDerivAt_interior hsol ht hy).2
  have hphiInt : IntervalIntegrable phi' volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le zero_le_one, phi'] using
      intervalDomain_solution_v_deriv_lift_continuousOn_Icc hsol hs
  have hFInt : IntervalIntegrable F' volume 0 1 := by
    simpa [F'] using intervalDomain_solution_v_lap_lift_intervalIntegrable hsol ht
  have hzero := (hsol.regularity.2.2.2.2.1 t ht).2
  simpa [phi, phi', F, F'] using
    (intervalFluxByParts_open hphiCont hFCont hphi hF hphiInt hFInt
      hzero.2.1 hzero.2.2)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- At `γ = 1`, subtracting the constant equilibrium from the elliptic
equation gives `ν(u-u*) = μ(v-v*) - vₓₓ` on the open interval. -/
theorem intervalDomain_minimal_elliptic_difference
    {p : CM2Params} {T t uStar vStar y : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hgamma : p.γ = 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) (hy : y ∈ Ioo (0 : ℝ) 1) :
    p.ν * (intervalDomainLift (u t) y - uStar) =
      p.μ * (intervalDomainLift (v t) y - vStar) -
        deriv (fun z => deriv (intervalDomainLift (v t)) z) y := by
  let x : intervalDomainPoint := ⟨y, Ioo_subset_Icc_self hy⟩
  have hpde := hsol.pde_v ht.1 ht.2 (x := x) hy
  have hu : u t x = intervalDomainLift (u t) y := by
    simp [x, intervalDomainLift, Ioo_subset_Icc_self hy]
  have hv : v t x = intervalDomainLift (v t) y := by
    simp [x, intervalDomainLift, Ioo_subset_Icc_self hy]
  have hlap : intervalDomain.laplacian (v t) x =
      deriv (fun z => deriv (intervalDomainLift (v t)) z) y := rfl
  have heq' : p.μ * vStar = p.ν * uStar := by
    simpa [hgamma] using heq.elliptic_relation
  rw [hlap, hu, hv, hgamma, Real.rpow_one] at hpde
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The squared signal Laplacian is integrable on a classical `γ = 1` slice;
the elliptic equation represents it by continuous zeroth-order fields. -/
theorem intervalDomain_minimal_signal_lap_sq_intervalIntegrable
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hgamma : p.γ = 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    IntervalIntegrable
      (fun y =>
        (deriv (fun z => deriv (intervalDomainLift (v t)) z) y) ^ 2)
      volume 0 1 := by
  let U : ℝ → ℝ := fun y => intervalDomainLift (u t) y - uStar
  let W : ℝ → ℝ := fun y => intervalDomainLift (v t) y - vStar
  let Lap : ℝ → ℝ :=
    fun y => deriv (fun z => deriv (intervalDomainLift (v t)) z) y
  have hUCont : ContinuousOn U (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn).sub
      continuousOn_const
  have hWCont : ContinuousOn W (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn).sub
      continuousOn_const
  have hrepCont : ContinuousOn
      (fun y => p.μ * W y - p.ν * U y) (uIcc (0 : ℝ) 1) :=
    (hWCont.const_mul p.μ).sub (hUCont.const_mul p.ν)
  have hrepSqInt : IntervalIntegrable
      (fun y => (p.μ * W y - p.ν * U y) ^ 2) volume 0 1 :=
    (hrepCont.pow 2).intervalIntegrable
  have hLapSqInt : IntervalIntegrable (fun y => (Lap y) ^ 2) volume 0 1 := by
    refine hrepSqInt.congr_ae ?_
    rw [uIoc_of_le zero_le_one]
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    have hnull : volume ({(1 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
    refine (ae_iff).2 (measure_mono_null ?_ hnull)
    intro y hy
    simp only [mem_ofPred_eq] at hy
    push Not at hy
    obtain ⟨hyIoc, hne⟩ := hy
    simp only [mem_singleton_iff]
    by_contra hy1
    have hdiff := intervalDomain_minimal_elliptic_difference
      hgamma heq hsol ht ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hy1⟩
    apply hne
    dsimp [U, W, Lap]
    have hrearranged :
        p.μ * (intervalDomainLift (v t) y - vStar) -
            p.ν * (intervalDomainLift (u t) y - uStar) =
          deriv (fun z => deriv (intervalDomainLift (v t)) z) y := by
      linarith
    rw [hrearranged]
  simpa [Lap] using hLapSqInt
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The scaled cross pairing has the symmetric resolvent representation. -/
theorem intervalDomain_minimal_signal_pairing_scaled
    {p : CM2Params} {T s t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hgamma : p.γ = 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hs : s ∈ Ioo (0 : ℝ) T) (ht : t ∈ Ioo (0 : ℝ) T) :
    p.ν * (∫ y in (0 : ℝ)..1,
        (intervalDomainLift (u t) y - uStar) *
          (intervalDomainLift (v s) y - vStar)) =
      p.μ * (∫ y in (0 : ℝ)..1,
        (intervalDomainLift (v t) y - vStar) *
          (intervalDomainLift (v s) y - vStar)) +
        ∫ y in (0 : ℝ)..1,
          deriv (intervalDomainLift (v t)) y *
            deriv (intervalDomainLift (v s)) y := by
  let A : ℝ → ℝ := fun y => intervalDomainLift (u t) y - uStar
  let Ws : ℝ → ℝ := fun y => intervalDomainLift (v s) y - vStar
  let Wt : ℝ → ℝ := fun y => intervalDomainLift (v t) y - vStar
  let Lapt : ℝ → ℝ :=
    fun y => deriv (fun z => deriv (intervalDomainLift (v t)) z) y
  have hACont : ContinuousOn A (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn).sub
      continuousOn_const
  have hWsCont : ContinuousOn Ws (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((hsol.regularity.2.2.2.2.1 s hs).2.1.continuousOn).sub
      continuousOn_const
  have hWtCont : ContinuousOn Wt (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn).sub
      continuousOn_const
  have hAInt : IntervalIntegrable A volume 0 1 := hACont.intervalIntegrable
  have hWsInt : IntervalIntegrable Ws volume 0 1 := hWsCont.intervalIntegrable
  have hWtInt : IntervalIntegrable Wt volume 0 1 := hWtCont.intervalIntegrable
  have hLapInt : IntervalIntegrable Lapt volume 0 1 := by
    simpa [Lapt] using intervalDomain_solution_v_lap_lift_intervalIntegrable hsol ht
  have hAWs : IntervalIntegrable (fun y => A y * Ws y) volume 0 1 :=
    by simpa [mul_comm] using hAInt.continuousOn_mul hWsCont
  have hWtWs : IntervalIntegrable (fun y => Wt y * Ws y) volume 0 1 :=
    by simpa [mul_comm] using hWtInt.continuousOn_mul hWsCont
  have hLapWs : IntervalIntegrable (fun y => Lapt y * Ws y) volume 0 1 :=
    by simpa [mul_comm] using hLapInt.continuousOn_mul hWsCont
  have hpoint : EqOn (fun y => p.ν * (A y * Ws y))
      (fun y => p.μ * (Wt y * Ws y) - Lapt y * Ws y)
      (Ioo (0 : ℝ) 1) := by
    intro y hy
    have h := intervalDomain_minimal_elliptic_difference
      hgamma heq hsol ht hy
    calc
      p.ν * (A y * Ws y) = (p.ν * A y) * Ws y := by ring
      _ = (p.μ * Wt y - Lapt y) * Ws y := by rw [h]
      _ = p.μ * (Wt y * Ws y) - Lapt y * Ws y := by ring
  have hscaled :
      p.ν * (∫ y in (0 : ℝ)..1, A y * Ws y) =
        p.μ * (∫ y in (0 : ℝ)..1, Wt y * Ws y) -
          ∫ y in (0 : ℝ)..1, Lapt y * Ws y := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub
        (hWtWs.const_mul p.μ) hLapWs]
    apply intervalIntegral.integral_congr_ae
    have hnull : volume ({(1 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
    refine (ae_iff).2 (measure_mono_null ?_ hnull)
    intro y hy
    simp only [mem_ofPred_eq] at hy
    push Not at hy
    obtain ⟨hyIoc, hne⟩ := hy
    rw [uIoc_of_le zero_le_one] at hyIoc
    simp only [mem_singleton_iff]
    by_contra hy1
    exact hne (hpoint ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hy1⟩)
  have hibp := intervalDomain_minimal_signal_cross_ibp
    (vStar := vStar) hsol hs ht
  have hLapComm : (∫ y in (0 : ℝ)..1, Lapt y * Ws y) =
      ∫ y in (0 : ℝ)..1, Ws y * Lapt y := by
    apply intervalIntegral.integral_congr
    intro y _
    ring
  have hGradComm : (∫ y in (0 : ℝ)..1,
      deriv (intervalDomainLift (v s)) y *
        deriv (intervalDomainLift (v t)) y) =
      ∫ y in (0 : ℝ)..1,
        deriv (intervalDomainLift (v t)) y *
          deriv (intervalDomainLift (v s)) y := by
    apply intervalIntegral.integral_congr
    intro y _
    ring
  rw [hLapComm, hibp, hGradComm] at hscaled
  dsimp [A, Ws, Wt] at hscaled
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On a classical `γ = 1` slice, the physical signal energy is the positive
elliptic pairing `ν∫(u-u*)(v-v*)`. -/
theorem intervalDomain_chemotaxisSignalEnergy_eq_pairing
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hgamma : p.γ = 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    chemotaxisSignalEnergy intervalDomain p.μ vStar v t =
      p.ν * (∫ y in (0 : ℝ)..1,
        (intervalDomainLift (u t) y - uStar) *
          (intervalDomainLift (v t) y - vStar)) := by
  have hscaled := intervalDomain_minimal_signal_pairing_scaled
    hgamma heq hsol ht ht
  rw [show (∫ y in (0 : ℝ)..1,
      deriv (intervalDomainLift (v t)) y *
        deriv (intervalDomainLift (v t)) y) =
      ∫ y in (0 : ℝ)..1, (deriv (intervalDomainLift (v t)) y) ^ 2 from by
        apply intervalIntegral.integral_congr
        intro y _
        ring] at hscaled
  have henergy :
      chemotaxisSignalEnergy intervalDomain p.μ vStar v t =
        p.μ * (∫ y in (0 : ℝ)..1,
          (intervalDomainLift (v t) y - vStar) *
            (intervalDomainLift (v t) y - vStar)) +
          ∫ y in (0 : ℝ)..1,
            (deriv (intervalDomainLift (v t)) y) ^ 2 := by
    have hvalueCont : ContinuousOn
        (fun y => intervalDomainLift (v t) y - vStar) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact ((hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn).sub
        continuousOn_const
    have hvalueInt : IntervalIntegrable
        (fun y => p.μ *
          ((intervalDomainLift (v t) y - vStar) *
            (intervalDomainLift (v t) y - vStar))) volume 0 1 := by
      exact ((hvalueCont.mul hvalueCont).const_mul p.μ).intervalIntegrable
    have hgradCont : ContinuousOn
        (fun y => (deriv (intervalDomainLift (v t)) y) ^ 2)
        (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact (intervalDomain_solution_v_deriv_lift_continuousOn_Icc hsol ht).pow 2
    have hgradInt : IntervalIntegrable
        (fun y => (deriv (intervalDomainLift (v t)) y) ^ 2) volume 0 1 :=
      hgradCont.intervalIntegrable
    unfold chemotaxisSignalEnergy intervalDomain intervalDomainIntegral
    rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add hvalueInt hgradInt]
    apply intervalIntegral.integral_congr_ae
    have hnull : volume ({(1 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
    refine (ae_iff).2 (measure_mono_null ?_ hnull)
    intro y hy
    simp only [mem_ofPred_eq] at hy
    push Not at hy
    obtain ⟨hyIoc, hne⟩ := hy
    rw [uIoc_of_le zero_le_one] at hyIoc
    simp only [mem_singleton_iff]
    by_contra hy1
    have hyIoo : y ∈ Ioo (0 : ℝ) 1 :=
      ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hy1⟩
    have hliftDiff :
        (fun z => intervalDomainLift (fun x => v t x - vStar) z) =ᶠ[𝓝 y]
          fun z => intervalDomainLift (v t) z - vStar := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo hyIoo] with z hz
      have hzIcc := Ioo_subset_Icc_self hz
      simp [intervalDomainLift, hzIcc]
    have hderiv :
        deriv (intervalDomainLift (fun x => v t x - vStar)) y =
          deriv (intervalDomainLift (v t)) y := by
      rw [hliftDiff.deriv_eq]
      simp
    have hyIcc := Ioo_subset_Icc_self hyIoo
    apply hne
    simp only [intervalDomainLift, hyIcc, dif_pos, intervalDomainGradNorm]
    rw [hderiv, sq_abs]
    ring
  exact henergy.trans hscaled.symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A reusable closed-slab Leibniz rule for jointly continuous scalar fields on
the unit interval. -/
theorem intervalDomain_joint_intervalIntegral_hasDerivAt
    {T t : ℝ} {F F' : ℝ → ℝ → ℝ}
    (ht : t ∈ Ioo (0 : ℝ) T)
    (hF : ContinuousOn (Function.uncurry F)
      (Ioo (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1))
    (hF' : ContinuousOn (Function.uncurry F')
      (Ioo (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1))
    (hdiff : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun r => F r y) (F' s y) s) :
    HasDerivAt (fun s => ∫ y in (0 : ℝ)..1, F s y)
      (∫ y in (0 : ℝ)..1, F' t y) t := by
  obtain ⟨delta, hdelta, hball, hIcc⟩ :=
    Chemotaxis.Paper2.exists_closedSlab_subset ht
  have hslab := hF'.mono (Set.prod_mono hIcc (le_refl _))
  obtain ⟨bound, hboundInt, hbound⟩ :=
    exists_bound_of_continuousOn_slab hdelta hslab
  have hFint : IntervalIntegrable (F t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact Chemotaxis.Paper2.intervalDomain_continuousOn_timeSlice hF ht
  have hFmeas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (F s) intervalDomainInteriorMeasure := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact ((Chemotaxis.Paper2.intervalDomain_continuousOn_timeSlice hF hs).mono
      Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hF'meas : AEStronglyMeasurable (F' t)
      intervalDomainInteriorMeasure :=
    ((Chemotaxis.Paper2.intervalDomain_continuousOn_timeSlice hF' ht).mono
      Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hdiffAE : ∀ᵐ y ∂intervalDomainInteriorMeasure,
      ∀ s ∈ Metric.ball t delta,
        HasDerivAt (fun r => F r y) (F' s y) s := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
    exact Filter.Eventually.of_forall fun y hy s hs =>
      hdiff s (hball hs) y hy
  exact intervalIntegral_hasDerivAt_time_of_local hdelta hFmeas hFint
    hF'meas hbound hboundInt hdiffAE
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Genuine time derivative of the diagonal signal pairing. -/
theorem intervalDomain_minimal_signal_pairing_hasDerivAt
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    HasDerivAt
      (intervalDomainMinimalSignalPairing u v uStar vStar)
      (∫ y in (0 : ℝ)..1,
        intervalDomainMinimalSignalPairingTimeIntegrand
          u v uStar vStar t y) t := by
  let F : ℝ → ℝ → ℝ :=
    intervalDomainMinimalSignalPairingIntegrand u v uStar vStar
  let F' : ℝ → ℝ → ℝ :=
    intervalDomainMinimalSignalPairingTimeIntegrand u v uStar vStar
  have hU := hsol.regularity.2.2.2.2.2.2.1
  have hV := hsol.regularity.2.2.2.2.2.2.2
  have hUt := hsol.regularity.2.2.2.2.2.1.1
  have hVt := hsol.regularity.2.2.2.2.2.1.2
  have hF : ContinuousOn (Function.uncurry F)
      (Ioo (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) := by
    change ContinuousOn (fun q : ℝ × ℝ =>
      (intervalDomainLift (u q.1) q.2 - uStar) *
        (intervalDomainLift (v q.1) q.2 - vStar)) _
    exact (hU.sub continuousOn_const).mul (hV.sub continuousOn_const)
  have hF' : ContinuousOn (Function.uncurry F')
      (Ioo (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) := by
    change ContinuousOn (fun q : ℝ × ℝ =>
      deriv (fun r => intervalDomainLift (u r) q.2) q.1 *
          (intervalDomainLift (v q.1) q.2 - vStar) +
        (intervalDomainLift (u q.1) q.2 - uStar) *
          deriv (fun r => intervalDomainLift (v r) q.2) q.1) _
    exact (hUt.mul (hV.sub continuousOn_const)).add
      ((hU.sub continuousOn_const).mul hVt)
  have hdiff : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun r => F r y) (F' s y) s := by
    intro s hs y hy
    have hyIcc := Ioo_subset_Icc_self hy
    let x : intervalDomainPoint := ⟨y, hyIcc⟩
    have hu : HasDerivAt (fun r => intervalDomainLift (u r) y)
        (deriv (fun r => intervalDomainLift (u r) y) s) s := by
      have heq : (fun r => intervalDomainLift (u r) y) = fun r => u r x := by
        funext r
        simp [intervalDomainLift, hyIcc, x]
      rw [heq]
      exact (hsol.regularity.2.1 x s hs).1.1.hasDerivAt
    have hv : HasDerivAt (fun r => intervalDomainLift (v r) y)
        (deriv (fun r => intervalDomainLift (v r) y) s) s := by
      have heq : (fun r => intervalDomainLift (v r) y) = fun r => v r x := by
        funext r
        simp [intervalDomainLift, hyIcc, x]
      rw [heq]
      exact (hsol.regularity.2.1 x s hs).1.2.hasDerivAt
    exact (hu.sub_const uStar).mul (hv.sub_const vStar)
  exact intervalDomain_joint_intervalIntegral_hasDerivAt ht hF hF' hdiff
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Concrete signal-energy derivative identity for Theorem 2.5(ii), obtained
without assuming a signal-energy derivative interface. -/
theorem intervalDomain_minimal_signal_energy_hasDerivAt
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hgamma : p.γ = 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    HasDerivAt
      (fun s => chemotaxisSignalEnergy intervalDomain p.μ vStar v s)
      (2 * p.ν * (∫ y in (0 : ℝ)..1,
        deriv (fun r => intervalDomainLift (u r) y) t *
          (intervalDomainLift (v t) y - vStar))) t := by
  have hpair := intervalDomain_minimal_signal_pairing_hasDerivAt
    (uStar := uStar) (vStar := vStar) hsol ht
  have hslope := intervalDomain_minimal_signal_pairing_slope_eq_twice
    hgamma heq hsol ht
  have hscaled := hpair.const_mul p.ν
  have hlocal :
      (fun s => chemotaxisSignalEnergy intervalDomain p.μ vStar v s) =ᶠ[𝓝 t]
        fun s => p.ν * intervalDomainMinimalSignalPairing
          u v uStar vStar s := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    simpa [intervalDomainMinimalSignalPairing,
      intervalDomainMinimalSignalPairingIntegrand] using
        intervalDomain_chemotaxisSignalEnergy_eq_pairing
          hgamma heq hsol hs
  apply hlocal.hasDerivAt_iff.2
  refine hscaled.congr_deriv ?_
  rw [hslope]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise minimal-model parabolic equation in lifted coordinates. -/
theorem intervalDomain_minimal_u_timeDeriv_pde
    {p : CM2Params} {T t y : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (ha0 : p.a = 0) (hb0 : p.b = 0)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) (hy : y ∈ Ioo (0 : ℝ) 1) :
    deriv (fun r => intervalDomainLift (u r) y) t =
      deriv (fun z => deriv (intervalDomainLift (u t)) z) y -
        p.χ₀ * deriv (intervalFlux p (u t) (v t)) y := by
  let x : intervalDomainPoint := ⟨y, Ioo_subset_Icc_self hy⟩
  have htime :
      deriv (fun r => intervalDomainLift (u r) y) t =
        intervalDomain.timeDeriv u t x := by
    have heq : (fun r => intervalDomainLift (u r) y) = fun r => u r x := by
      funext r
      simp [intervalDomainLift, x, Ioo_subset_Icc_self hy]
    rw [heq]
    rfl
  have hpde := hsol.pde_u ht.1 ht.2 (x := x) hy
  rw [htime, hpde]
  change
    intervalDomainLaplacian (u t) x -
      p.χ₀ * intervalDomainChemotaxisDiv p (u t) (v t) x +
        u t x * (p.a - p.b * (u t x) ^ p.α) = _
  simp only [intervalDomainLaplacian, intervalDomainChemotaxisDiv]
  have hu : u t x = intervalDomainLift (u t) y := by
    simp [intervalDomainLift, x, Ioo_subset_Icc_self hy]
  rw [hu, ha0, hb0]
  dsimp [x]
  have hfluxeq :
      (fun yy : ℝ => intervalDomainLift (u t) yy *
        deriv (intervalDomainLift (v t)) yy /
          (1 + intervalDomainLift (v t) yy) ^ p.β) =
        intervalFlux p (u t) (v t) := rfl
  rw [hfluxeq]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Cross integration by parts between the signal difference and the
parabolic Laplacian. -/
theorem intervalDomain_minimal_signal_u_lap_cross_ibp
    {p : CM2Params} {T t vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    (∫ y in (0 : ℝ)..1,
        (intervalDomainLift (v t) y - vStar) *
          deriv (fun z => deriv (intervalDomainLift (u t)) z) y) =
      -∫ y in (0 : ℝ)..1,
        deriv (intervalDomainLift (v t)) y *
          deriv (intervalDomainLift (u t)) y := by
  let phi : ℝ → ℝ := fun y => intervalDomainLift (v t) y - vStar
  let phi' : ℝ → ℝ := fun y => deriv (intervalDomainLift (v t)) y
  let F : ℝ → ℝ := fun y => deriv (intervalDomainLift (u t)) y
  let F' : ℝ → ℝ :=
    fun y => deriv (fun z => deriv (intervalDomainLift (u t)) z) y
  have hphiCont : ContinuousOn phi (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn).sub
      continuousOn_const
  have hFCont : ContinuousOn F (uIcc (0 : ℝ) 1) := by
    simpa [uIcc_of_le zero_le_one, F] using
      solution_deriv_lift_continuousOn_Icc hsol ht
  have hphi : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt phi (phi' y) y := by
    intro y hy
    simpa [phi, phi'] using
      (intervalDomain_solution_v_lift_hasDerivAt_interior hsol ht hy).1.sub_const vStar
  have hF : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' y) y := by
    intro y hy
    simpa [F, F'] using (lift_hasDerivAt_interior hsol ht hy).2
  have hphiInt : IntervalIntegrable phi' volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le zero_le_one, phi'] using
      intervalDomain_solution_v_deriv_lift_continuousOn_Icc hsol ht
  have hFInt : IntervalIntegrable F' volume 0 1 := by
    simpa [F'] using solution_lap_lift_intervalIntegrable hsol ht
  have hzero := (hsol.regularity.2.2.2.2.1 t ht).1
  simpa [phi, phi', F, F'] using
    intervalFluxByParts_open hphiCont hFCont hphi hF hphiInt hFInt
      hzero.2.1 hzero.2.2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Cross integration by parts for the chemotaxis divergence. -/
theorem intervalDomain_minimal_signal_flux_cross_ibp
    {p : CM2Params} {T t vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    (∫ y in (0 : ℝ)..1,
        (intervalDomainLift (v t) y - vStar) *
          deriv (intervalFlux p (u t) (v t)) y) =
      -∫ y in (0 : ℝ)..1,
        deriv (intervalDomainLift (v t)) y *
          intervalFlux p (u t) (v t) y := by
  let phi : ℝ → ℝ := fun y => intervalDomainLift (v t) y - vStar
  let phi' : ℝ → ℝ := fun y => deriv (intervalDomainLift (v t)) y
  let F : ℝ → ℝ := intervalFlux p (u t) (v t)
  let F' : ℝ → ℝ := fun y => deriv F y
  have hphiCont : ContinuousOn phi (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn).sub
      continuousOn_const
  have hFCont : ContinuousOn F (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (flux_contDiffOn_Icc hsol ht).continuousOn
  have hphi : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt phi (phi' y) y := by
    intro y hy
    simpa [phi, phi'] using
      (intervalDomain_solution_v_lift_hasDerivAt_interior hsol ht hy).1.sub_const vStar
  have hF : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' y) y := by
    intro y hy
    exact (((flux_contDiffOn_Ioo_of_solution hsol ht).differentiableOn
      (by norm_num)).differentiableAt
        (IsOpen.mem_nhds isOpen_Ioo hy)).hasDerivAt
  have hphiInt : IntervalIntegrable phi' volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le zero_le_one, phi'] using
      intervalDomain_solution_v_deriv_lift_continuousOn_Icc hsol ht
  have hFInt : IntervalIntegrable F' volume 0 1 := by
    simpa [F, F'] using solution_deriv_flux_intervalIntegrable hsol ht
  have hzero := flux_endpoint_zero hsol ht
  simpa [phi, phi', F, F'] using
    intervalFluxByParts_open hphiCont hFCont hphi hF hphiInt hFInt
      hzero.1 hzero.2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Testing the minimal parabolic equation against `v-vStar`. -/
theorem intervalDomain_minimal_signal_ut_pairing_pde
    {p : CM2Params} {T t vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (ha0 : p.a = 0) (hb0 : p.b = 0)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    (∫ y in (0 : ℝ)..1,
        deriv (fun r => intervalDomainLift (u r) y) t *
          (intervalDomainLift (v t) y - vStar)) =
      -(∫ y in (0 : ℝ)..1,
          deriv (intervalDomainLift (u t)) y *
            deriv (intervalDomainLift (v t)) y) +
        p.χ₀ * (∫ y in (0 : ℝ)..1,
          intervalDomainLift (u t) y *
            (deriv (intervalDomainLift (v t)) y) ^ 2 /
              (1 + intervalDomainLift (v t) y) ^ p.β) := by
  let Ut : ℝ → ℝ :=
    fun y => deriv (fun r => intervalDomainLift (u r) y) t
  let W : ℝ → ℝ := fun y => intervalDomainLift (v t) y - vStar
  let Lap : ℝ → ℝ :=
    fun y => deriv (fun z => deriv (intervalDomainLift (u t)) z) y
  let Fd : ℝ → ℝ := fun y => deriv (intervalFlux p (u t) (v t)) y
  have hUtCont : ContinuousOn Ut (Icc (0 : ℝ) 1) := by
    simpa [Ut] using Chemotaxis.Paper2.intervalDomain_continuousOn_timeSlice
      hsol.regularity.2.2.2.2.2.1.1 ht
  have hWCont : ContinuousOn W (Icc (0 : ℝ) 1) := by
    exact ((hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn).sub
      continuousOn_const
  have hWContU : ContinuousOn W (uIcc (0 : ℝ) 1) := by
    simpa [uIcc_of_le zero_le_one] using hWCont
  have hLapInt : IntervalIntegrable Lap volume 0 1 := by
    simpa [Lap] using solution_lap_lift_intervalIntegrable hsol ht
  have hFdInt : IntervalIntegrable Fd volume 0 1 := by
    simpa [Fd] using solution_deriv_flux_intervalIntegrable hsol ht
  have hUtWInt : IntervalIntegrable (fun y => Ut y * W y) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    have hsimpa := hUtCont.mul hWCont; simp only [zero_le_one, uIcc_of_le] at hsimpa ⊢; exact hsimpa
  have hWLapInt : IntervalIntegrable (fun y => W y * Lap y) volume 0 1 :=
    hLapInt.continuousOn_mul hWContU
  have hWFdInt : IntervalIntegrable (fun y => W y * Fd y) volume 0 1 :=
    hFdInt.continuousOn_mul hWContU
  have hpoint : EqOn (fun y => Ut y * W y)
      (fun y => W y * Lap y - p.χ₀ * (W y * Fd y))
      (Ioo (0 : ℝ) 1) := by
    intro y hy
    have h := intervalDomain_minimal_u_timeDeriv_pde
      ha0 hb0 hsol ht hy
    dsimp [Ut, W, Lap, Fd]
    rw [h]
    ring
  have hintegral :
      (∫ y in (0 : ℝ)..1, Ut y * W y) =
        (∫ y in (0 : ℝ)..1, W y * Lap y) -
          p.χ₀ * (∫ y in (0 : ℝ)..1, W y * Fd y) := by
    calc
      (∫ y in (0 : ℝ)..1, Ut y * W y) =
          ∫ y in (0 : ℝ)..1,
            W y * Lap y - p.χ₀ * (W y * Fd y) := by
        apply intervalIntegral.integral_congr_ae
        have hnull : volume ({(1 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
        refine (ae_iff).2 (measure_mono_null ?_ hnull)
        intro y hy
        simp only [mem_ofPred_eq] at hy
        push Not at hy
        obtain ⟨hyIoc, hne⟩ := hy
        rw [uIoc_of_le zero_le_one] at hyIoc
        simp only [mem_singleton_iff]
        by_contra hy1
        exact hne (hpoint ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hy1⟩)
      _ = (∫ y in (0 : ℝ)..1, W y * Lap y) -
          ∫ y in (0 : ℝ)..1, p.χ₀ * (W y * Fd y) := by
        rw [intervalIntegral.integral_sub hWLapInt (hWFdInt.const_mul p.χ₀)]
      _ = (∫ y in (0 : ℝ)..1, W y * Lap y) -
          p.χ₀ * (∫ y in (0 : ℝ)..1, W y * Fd y) := by
        rw [intervalIntegral.integral_const_mul]
  have hlap := intervalDomain_minimal_signal_u_lap_cross_ibp
    (vStar := vStar) hsol ht
  have hflux := intervalDomain_minimal_signal_flux_cross_ibp
    (vStar := vStar) hsol ht
  have hchem :
      (∫ y in (0 : ℝ)..1,
        deriv (intervalDomainLift (v t)) y *
          intervalFlux p (u t) (v t) y) =
        ∫ y in (0 : ℝ)..1,
          intervalDomainLift (u t) y *
            (deriv (intervalDomainLift (v t)) y) ^ 2 /
              (1 + intervalDomainLift (v t) y) ^ p.β := by
    apply intervalIntegral.integral_congr
    intro y _
    unfold intervalFlux
    ring
  rw [hlap, hflux, hchem] at hintegral
  dsimp [Ut, W, Lap, Fd] at hintegral
  have hgradComm :
      (∫ y in (0 : ℝ)..1,
        deriv (intervalDomainLift (v t)) y *
          deriv (intervalDomainLift (u t)) y) =
        ∫ y in (0 : ℝ)..1,
          deriv (intervalDomainLift (u t)) y *
            deriv (intervalDomainLift (v t)) y := by
    apply intervalIntegral.integral_congr
    intro y _
    ring
  rw [hgradComm] at hintegral
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Cross integration by parts between the population difference and the
signal Laplacian. -/
theorem intervalDomain_minimal_u_signal_lap_cross_ibp
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    (∫ y in (0 : ℝ)..1,
        (intervalDomainLift (u t) y - uStar) *
          deriv (fun z => deriv (intervalDomainLift (v t)) z) y) =
      -∫ y in (0 : ℝ)..1,
        deriv (intervalDomainLift (u t)) y *
          deriv (intervalDomainLift (v t)) y := by
  let phi : ℝ → ℝ := fun y => intervalDomainLift (u t) y - uStar
  let phi' : ℝ → ℝ := fun y => deriv (intervalDomainLift (u t)) y
  let F : ℝ → ℝ := fun y => deriv (intervalDomainLift (v t)) y
  let F' : ℝ → ℝ :=
    fun y => deriv (fun z => deriv (intervalDomainLift (v t)) z) y
  have hphiCont : ContinuousOn phi (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn).sub
      continuousOn_const
  have hFCont : ContinuousOn F (uIcc (0 : ℝ) 1) := by
    simpa [uIcc_of_le zero_le_one, F] using
      intervalDomain_solution_v_deriv_lift_continuousOn_Icc hsol ht
  have hphi : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt phi (phi' y) y := by
    intro y hy
    simpa [phi, phi'] using
      (lift_hasDerivAt_interior hsol ht hy).1.sub_const uStar
  have hF : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' y) y := by
    intro y hy
    simpa [F, F'] using
      (intervalDomain_solution_v_lift_hasDerivAt_interior hsol ht hy).2
  have hphiInt : IntervalIntegrable phi' volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le zero_le_one, phi'] using
      solution_deriv_lift_continuousOn_Icc hsol ht
  have hFInt : IntervalIntegrable F' volume 0 1 := by
    simpa [F'] using intervalDomain_solution_v_lap_lift_intervalIntegrable hsol ht
  have hzero := (hsol.regularity.2.2.2.2.1 t ht).2
  simpa [phi, phi', F, F'] using
    intervalFluxByParts_open hphiCont hFCont hphi hF hphiInt hFInt
      hzero.2.1 hzero.2.2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The `γ = 1` elliptic equation converts the population--signal gradient
pairing into the two coercive signal terms. -/
theorem intervalDomain_minimal_signal_diffusion_pairing
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hgamma : p.γ = 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    -p.ν * (∫ y in (0 : ℝ)..1,
        deriv (intervalDomainLift (u t)) y *
          deriv (intervalDomainLift (v t)) y) =
      -(∫ y in (0 : ℝ)..1,
          (deriv (fun z => deriv (intervalDomainLift (v t)) z) y) ^ 2) -
        p.μ * (∫ y in (0 : ℝ)..1,
          (deriv (intervalDomainLift (v t)) y) ^ 2) := by
  let U : ℝ → ℝ := fun y => intervalDomainLift (u t) y - uStar
  let W : ℝ → ℝ := fun y => intervalDomainLift (v t) y - vStar
  let Lap : ℝ → ℝ :=
    fun y => deriv (fun z => deriv (intervalDomainLift (v t)) z) y
  have hUCont : ContinuousOn U (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn).sub
      continuousOn_const
  have hWCont : ContinuousOn W (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn).sub
      continuousOn_const
  have hLapInt : IntervalIntegrable Lap volume 0 1 := by
    simpa [Lap] using intervalDomain_solution_v_lap_lift_intervalIntegrable hsol ht
  have hULapInt : IntervalIntegrable (fun y => U y * Lap y) volume 0 1 := by
    simpa [mul_comm] using hLapInt.continuousOn_mul hUCont
  have hWLapInt : IntervalIntegrable (fun y => W y * Lap y) volume 0 1 := by
    simpa [mul_comm] using hLapInt.continuousOn_mul hWCont
  have hLapSqInt : IntervalIntegrable (fun y => (Lap y) ^ 2) volume 0 1 := by
    simpa [Lap] using intervalDomain_minimal_signal_lap_sq_intervalIntegrable
      hgamma heq hsol ht
  have hpoint : EqOn (fun y => p.ν * (U y * Lap y))
      (fun y => p.μ * (W y * Lap y) - (Lap y) ^ 2)
      (Ioo (0 : ℝ) 1) := by
    intro y hy
    have hdiff := intervalDomain_minimal_elliptic_difference
      hgamma heq hsol ht hy
    calc
      p.ν * (U y * Lap y) = (p.ν * U y) * Lap y := by ring
      _ = (p.μ * W y - Lap y) * Lap y := by rw [hdiff]
      _ = p.μ * (W y * Lap y) - (Lap y) ^ 2 := by ring
  have hscaled :
      p.ν * (∫ y in (0 : ℝ)..1, U y * Lap y) =
        p.μ * (∫ y in (0 : ℝ)..1, W y * Lap y) -
          ∫ y in (0 : ℝ)..1, (Lap y) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub
        (hWLapInt.const_mul p.μ) hLapSqInt]
    apply intervalIntegral.integral_congr_ae
    have hnull : volume ({(1 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
    refine (ae_iff).2 (measure_mono_null ?_ hnull)
    intro y hy
    simp only [mem_ofPred_eq] at hy
    push Not at hy
    obtain ⟨hyIoc, hne⟩ := hy
    rw [uIoc_of_le zero_le_one] at hyIoc
    simp only [mem_singleton_iff]
    by_contra hy1
    exact hne (hpoint ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hy1⟩)
  have huCross := intervalDomain_minimal_u_signal_lap_cross_ibp
    (uStar := uStar) hsol ht
  have hvCross := intervalDomain_minimal_signal_cross_ibp
    (vStar := vStar) hsol ht ht
  rw [huCross, hvCross] at hscaled
  dsimp [U, W, Lap] at hscaled
  ring_nf at hscaled ⊢
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Exact signal-energy dissipation identity for the minimal `γ = 1` model. -/
theorem intervalDomain_minimal_signal_energy_hasDerivAt_pde
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (ha0 : p.a = 0) (hb0 : p.b = 0) (hgamma : p.γ = 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    HasDerivAt
      (fun s => chemotaxisSignalEnergy intervalDomain p.μ vStar v s)
      (-2 * (∫ y in (0 : ℝ)..1,
          (deriv (fun z => deriv (intervalDomainLift (v t)) z) y) ^ 2) -
        2 * p.μ * (∫ y in (0 : ℝ)..1,
          (deriv (intervalDomainLift (v t)) y) ^ 2) +
        2 * p.ν * p.χ₀ * (∫ y in (0 : ℝ)..1,
          intervalDomainLift (u t) y *
            (deriv (intervalDomainLift (v t)) y) ^ 2 /
              (1 + intervalDomainLift (v t) y) ^ p.β)) t := by
  have henergy := intervalDomain_minimal_signal_energy_hasDerivAt
    hgamma heq hsol ht
  have hut := intervalDomain_minimal_signal_ut_pairing_pde
    (vStar := vStar) ha0 hb0 hsol ht
  have hdiff := intervalDomain_minimal_signal_diffusion_pairing
    hgamma heq hsol ht
  convert henergy using 1
  rw [hut]
  ring_nf at hdiff ⊢
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The literal second threshold in Theorem 2.5 leaves a positive signal
gradient coefficient. -/
theorem minimal2SignalCoefficient_pos
    (p : CM2Params) {uBar vLower : ℝ}
    (huBar : 0 < uBar) (hvLower : 0 ≤ vLower)
    (hchi : p.χ₀ < chiMinimal2Formula p uBar vLower) :
    0 < minimal2SignalCoefficient p uBar vLower := by
  let B : ℝ := (1 + vLower) ^ p.β
  have hB : 0 < B := by
    exact Real.rpow_pos_of_pos (by linarith) _
  have hden : 0 < p.ν * uBar := mul_pos p.hν huBar
  have hthird : p.χ₀ < p.μ * B / (p.ν * uBar) := by
    exact hchi.trans_le (by
      unfold chiMinimal2Formula
      exact min_le_right _ _)
  have hmul : p.χ₀ * (p.ν * uBar) < p.μ * B :=
    (lt_div_iff₀ hden).1 hthird
  have hnum : p.ν * p.χ₀ * uBar < p.μ * B := by
    nlinarith
  have hquot : p.ν * p.χ₀ * uBar / B < p.μ :=
    (div_lt_iff₀ hB).2 (by simpa [mul_comm] using hnum)
  simpa [minimal2SignalCoefficient, B] using sub_pos.mpr hquot
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On one classical slice in the eventual box, the chemotaxis integral is
bounded by the constant box ratio times the signal-gradient energy. -/
theorem intervalDomain_minimal_signal_chemotaxis_integral_le
    {p : CM2Params} {T t uBar vLower : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T)
    (hbeta : 1 ≤ p.β) (huBar : 0 < uBar) (hvLower : 0 ≤ vLower)
    (hupper : ∀ x : intervalDomainPoint, u t x ≤ uBar)
    (hfloor : ∀ x : intervalDomainPoint, vLower ≤ v t x) :
    (∫ y in (0 : ℝ)..1,
        intervalDomainLift (u t) y *
          (deriv (intervalDomainLift (v t)) y) ^ 2 /
            (1 + intervalDomainLift (v t) y) ^ p.β) ≤
      (uBar / (1 + vLower) ^ p.β) *
        (∫ y in (0 : ℝ)..1,
          (deriv (intervalDomainLift (v t)) y) ^ 2) := by
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let V : ℝ → ℝ := intervalDomainLift (v t)
  let Vx : ℝ → ℝ := deriv V
  let B : ℝ := (1 + vLower) ^ p.β
  have hUCont : ContinuousOn U (Icc (0 : ℝ) 1) := by
    simpa [U] using (hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn
  have hVCont : ContinuousOn V (Icc (0 : ℝ) 1) := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn
  have hVxCont : ContinuousOn Vx (Icc (0 : ℝ) 1) := by
    simpa [V, Vx] using
      intervalDomain_solution_v_deriv_lift_continuousOn_Icc hsol ht
  have hbasePos : ∀ y ∈ Icc (0 : ℝ) 1, 0 < 1 + V y := by
    intro y hy
    have hv : 0 ≤ V y := by
      simpa [V, intervalDomainLift, hy] using
        hsol.v_nonneg (x := (⟨y, hy⟩ : intervalDomainPoint)) ht.1 ht.2
    linarith
  have hdenCont : ContinuousOn (fun y => (1 + V y) ^ p.β)
      (Icc (0 : ℝ) 1) :=
    (continuousOn_const.add hVCont).rpow_const
      (fun y hy => Or.inl (ne_of_gt (hbasePos y hy)))
  have hleftCont : ContinuousOn
      (fun y => U y * (Vx y) ^ 2 / (1 + V y) ^ p.β)
      (Icc (0 : ℝ) 1) :=
    (hUCont.mul (hVxCont.pow 2)).div hdenCont
      (fun y hy => ne_of_gt (Real.rpow_pos_of_pos (hbasePos y hy) _))
  have hrightCont : ContinuousOn
      (fun y => (uBar / B) * (Vx y) ^ 2) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (hVxCont.pow 2)
  have hleftInt : IntervalIntegrable
      (fun y => U y * (Vx y) ^ 2 / (1 + V y) ^ p.β)
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le zero_le_one] using hleftCont
  have hrightInt : IntervalIntegrable
      (fun y => (uBar / B) * (Vx y) ^ 2) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le zero_le_one] using hrightCont
  have hBPos : 0 < B := Real.rpow_pos_of_pos (by linarith) _
  have hpoint : ∀ y ∈ Icc (0 : ℝ) 1,
      U y * (Vx y) ^ 2 / (1 + V y) ^ p.β ≤
        (uBar / B) * (Vx y) ^ 2 := by
    intro y hy
    have hUPos : 0 < U y := by
      simpa [U, intervalDomainLift, hy] using
        hsol.u_pos_prime (x := (⟨y, hy⟩ : intervalDomainPoint)) ht.1 ht.2
    have hUUpper : U y ≤ uBar := by
      simpa [U, intervalDomainLift, hy] using
        hupper (⟨y, hy⟩ : intervalDomainPoint)
    have hVFloor : vLower ≤ V y := by
      simpa [V, intervalDomainLift, hy] using
        hfloor (⟨y, hy⟩ : intervalDomainPoint)
    have hbaseLe : 1 + vLower ≤ 1 + V y := by linarith
    have hdenLe : B ≤ (1 + V y) ^ p.β := by
      exact Real.rpow_le_rpow (by linarith) hbaseLe (by linarith)
    have hratio : U y / (1 + V y) ^ p.β ≤ uBar / B :=
      div_le_div₀ huBar.le hUUpper hBPos hdenLe
    calc
      U y * (Vx y) ^ 2 / (1 + V y) ^ p.β =
          (U y / (1 + V y) ^ p.β) * (Vx y) ^ 2 := by ring
      _ ≤ (uBar / B) * (Vx y) ^ 2 :=
        mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
  have hmono := intervalIntegral.integral_mono_on
    (by norm_num : (0 : ℝ) ≤ 1) hleftInt hrightInt hpoint
  dsimp [U, V, Vx, B] at hmono ⊢
  rw [intervalIntegral.integral_const_mul] at hmono
  exact hmono
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Eventual-box absorption turns the exact PDE identity into a coercive
signal-energy slope estimate. -/
theorem intervalDomain_minimal_signal_energy_slope_le
    {p : CM2Params} {T t uStar vStar uBar vLower : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (ha0 : p.a = 0) (hb0 : p.b = 0) (hgamma : p.γ = 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T)
    (hbeta : 1 ≤ p.β) (huBar : 0 < uBar) (hvLower : 0 ≤ vLower)
    (hchi : 0 < p.χ₀)
    (hupper : ∀ x : intervalDomainPoint, u t x ≤ uBar)
    (hfloor : ∀ x : intervalDomainPoint, vLower ≤ v t x) :
    deriv (fun s => chemotaxisSignalEnergy intervalDomain p.μ vStar v s) t ≤
      -2 * (∫ y in (0 : ℝ)..1,
          (deriv (fun z => deriv (intervalDomainLift (v t)) z) y) ^ 2) -
        2 * minimal2SignalCoefficient p uBar vLower *
          (∫ y in (0 : ℝ)..1,
            (deriv (intervalDomainLift (v t)) y) ^ 2) := by
  have hder := intervalDomain_minimal_signal_energy_hasDerivAt_pde
    ha0 hb0 hgamma heq hsol ht
  have hchem := intervalDomain_minimal_signal_chemotaxis_integral_le
    hsol ht hbeta huBar hvLower hupper hfloor
  have hscale : 0 ≤ 2 * p.ν * p.χ₀ := by
    exact mul_nonneg (mul_nonneg (by norm_num) p.hν.le) hchi.le
  have hscaled := mul_le_mul_of_nonneg_left hchem hscale
  rw [hder.deriv]
  unfold minimal2SignalCoefficient
  ring_nf at hscaled ⊢
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The second minimal formula branch drives the signal energy to zero along
every positive bounded orbit with the equilibrium mass. -/
theorem intervalDomain_minimal2_signal_energy_tendsto_zero
    (p : CM2Params) (hm : p.m = 1)
    (ha0 : p.a = 0) (hb0 : p.b = 0) (hgamma : p.γ = 1)
    (hbeta : 1 ≤ p.β) {uStar vStar uBar vLower : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (huBar : 0 < uBar) (hvLower : 0 ≤ vLower)
    (hchi : 0 < p.χ₀)
    (hthreshold : p.χ₀ < chiMinimal2Formula p uBar vLower)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomain p u v)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomain u uStar)
    (hupper : ∀ᶠ t : ℝ in atTop,
      intervalDomain.supNorm (u t) ≤ uBar)
    (hfloor : ∀ᶠ t : ℝ in atTop,
      ∀ x : intervalDomainPoint, vLower ≤ v t x) :
    Tendsto
      (fun t => chemotaxisSignalEnergy intervalDomain p.μ vStar v t)
      atTop (𝓝 0) := by
  obtain ⟨s, hs, rate, hrate, hdecay⟩ :=
    intervalDomain_minimal2_signal_energy_exponential_decay
      p hm ha0 hb0 hgamma hbeta heq huBar hvLower hchi hthreshold
        huv hmass hupper hfloor
  have hexp0 :
      Tendsto (fun t : ℝ => Real.exp (-rate * (t - s))) atTop (𝓝 0) := by
    have hlinear :
        Tendsto (fun t : ℝ => (-rate) * t + rate * s) atTop atBot := by
      exact tendsto_atBot_add_const_right _ (rate * s)
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate))
    refine (Real.tendsto_exp_atBot.comp hlinear).congr' ?_
    filter_upwards with t
    apply congrArg Real.exp
    ring
  have hupper0 : Tendsto
      (fun t : ℝ =>
        chemotaxisSignalEnergy intervalDomain p.μ vStar v s *
          Real.exp (-rate * (t - s))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hexp0
  refine squeeze_zero' ?_ ?_ hupper0
  · exact Filter.Eventually.of_forall fun _ =>
      intervalDomain_chemotaxisSignalEnergy_nonneg p.hμ.le
  · exact eventually_atTop.2 ⟨s, fun t ht => hdecay t ht⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The coercive `vₓₓ` term has arbitrarily late small slices in the second
minimal formula branch. -/
theorem intervalDomain_minimal2_exists_late_signal_lap_lt
    (p : CM2Params)
    (ha0 : p.a = 0) (hb0 : p.b = 0) (hgamma : p.γ = 1)
    (hbeta : 1 ≤ p.β) {uStar vStar uBar vLower : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (huBar : 0 < uBar) (hvLower : 0 ≤ vLower)
    (hchi : 0 < p.χ₀)
    (hthreshold : p.χ₀ < chiMinimal2Formula p uBar vLower)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomain p u v)
    (hupper : ∀ᶠ t : ℝ in atTop,
      intervalDomain.supNorm (u t) ≤ uBar)
    (hfloor : ∀ᶠ t : ℝ in atTop,
      ∀ x : intervalDomainPoint, vLower ≤ v t x)
    {T q : ℝ} (hq : 0 < q) :
    ∃ t, T ≤ t ∧
      (∫ y in (0 : ℝ)..1,
        (deriv (fun z => deriv (intervalDomainLift (v t)) z) y) ^ 2) < q := by
  let c : ℝ := minimal2SignalCoefficient p uBar vLower
  have hc : 0 < c := by
    simpa [c] using minimal2SignalCoefficient_pos
      p huBar hvLower hthreshold
  rcases eventually_atTop.1 hupper with ⟨Tu, hTu⟩
  rcases eventually_atTop.1 hfloor with ⟨Tv, hTv⟩
  let Tbase : ℝ := max (max Tu Tv) (max T 1)
  have hTbase : 0 < Tbase :=
    lt_of_lt_of_le zero_lt_one
      ((le_max_right T 1).trans (le_max_right (max Tu Tv) (max T 1)))
  have hTle : T ≤ Tbase :=
    (le_max_left T 1).trans (le_max_right (max Tu Tv) (max T 1))
  have hTuLe : Tu ≤ Tbase :=
    (le_max_left Tu Tv).trans (le_max_left (max Tu Tv) (max T 1))
  have hTvLe : Tv ≤ Tbase :=
    (le_max_right Tu Tv).trans (le_max_left (max Tu Tv) (max T 1))
  let E : ℝ → ℝ := fun s =>
    chemotaxisSignalEnergy intervalDomain p.μ vStar v s
  let D : ℝ → ℝ := fun s => ∫ y in (0 : ℝ)..1,
    (deriv (fun z => deriv (intervalDomainLift (v s)) z) y) ^ 2
  obtain ⟨t, htbase, htSmall⟩ :=
    exists_late_dissipation_lt_of_nonnegative_energy_on_Ici
      (E := E) (D := D) (slope := fun s => deriv E s)
      (c := (2 : ℝ)) (T := Tbase) (q := q)
      (by norm_num) hTbase hq
      (fun _ _ => by
        dsimp [E]
        exact intervalDomain_chemotaxisSignalEnergy_nonneg p.hμ.le)
      (fun s hs => by
        have hH : 0 < s + 1 := by linarith
        have hsmem : s ∈ Ioo (0 : ℝ) (s + 1) := ⟨hs, by linarith⟩
        have horig := intervalDomain_minimal_signal_energy_hasDerivAt_pde
          ha0 hb0 hgamma heq (huv.classical (s + 1) hH) hsmem
        exact (by
          simpa [E] using horig.differentiableAt.hasDerivAt))
      (fun s hs => by
        have hs0 : 0 < s := lt_of_lt_of_le hTbase hs
        have hH : 0 < s + 1 := by linarith
        have hsmem : s ∈ Ioo (0 : ℝ) (s + 1) := ⟨hs0, by linarith⟩
        let hsol := huv.classical (s + 1) hH
        have hsup : intervalDomain.supNorm (u s) ≤ uBar :=
          hTu s (hTuLe.trans hs)
        have hpoint : ∀ x : intervalDomainPoint, u s x ≤ uBar := by
          intro x
          have hx :=
            IntervalChiNegH1PhysicalResolverSupBounds.intervalDomainLift_le_supNorm_of_classical
              hsol hsmem x.property
          have hx' : u s x ≤ intervalDomain.supNorm (u s) := by
            simpa [intervalDomainLift, x.property] using hx
          exact hx'.trans hsup
        have hVfloor : ∀ x : intervalDomainPoint, vLower ≤ v s x :=
          hTv s (hTvLe.trans hs)
        have hslope := intervalDomain_minimal_signal_energy_slope_le
          ha0 hb0 hgamma heq hsol hsmem hbeta huBar hvLower hchi
            hpoint hVfloor
        have hGnonneg : 0 ≤
            ∫ y in (0 : ℝ)..1,
              (deriv (intervalDomainLift (v s)) y) ^ 2 :=
          intervalIntegral.integral_nonneg (by norm_num)
            (fun _ _ => sq_nonneg _)
        dsimp [E, D]
        exact le_trans hslope (by nlinarith [mul_nonneg hc.le hGnonneg]))
  exact ⟨t, hTle.trans htbase, by simpa [D] using htSmall⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The decaying signal energy and arbitrarily late small signal-Laplacian
slices force arbitrarily late small population `L²` slices. -/
theorem intervalDomain_minimal2_exists_late_l2_lt
    (p : CM2Params) (hm : p.m = 1)
    (ha0 : p.a = 0) (hb0 : p.b = 0) (hgamma : p.γ = 1)
    (hbeta : 1 ≤ p.β) {uStar vStar uBar vLower : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (huBar : 0 < uBar) (hvLower : 0 ≤ vLower)
    (hchi : 0 < p.χ₀)
    (hthreshold : p.χ₀ < chiMinimal2Formula p uBar vLower)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomain p u v)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomain u uStar)
    (hupper : ∀ᶠ t : ℝ in atTop,
      intervalDomain.supNorm (u t) ≤ uBar)
    (hfloor : ∀ᶠ t : ℝ in atTop,
      ∀ x : intervalDomainPoint, vLower ≤ v t x)
    {T q : ℝ} (hq : 0 < q) :
    ∃ t, T ≤ t ∧
      (∫ y in (0 : ℝ)..1,
        (intervalDomainLift (u t) y - uStar) ^ 2) < q := by
  let E : ℝ → ℝ := fun s =>
    chemotaxisSignalEnergy intervalDomain p.μ vStar v s
  let L2 : ℝ → ℝ := fun s => ∫ y in (0 : ℝ)..1,
    (intervalDomainLift (u s) y - uStar) ^ 2
  let Lap2 : ℝ → ℝ := fun s => ∫ y in (0 : ℝ)..1,
    (deriv (fun z => deriv (intervalDomainLift (v s)) z) y) ^ 2
  let energyTarget : ℝ := q * p.ν ^ 2 / (8 * p.μ)
  let lapTarget : ℝ := q * p.ν ^ 2 / 8
  have henergyTarget : 0 < energyTarget := by
    dsimp [energyTarget]
    exact div_pos (mul_pos hq (sq_pos_of_pos p.hν))
      (mul_pos (by norm_num) p.hμ)
  have hlapTarget : 0 < lapTarget := by
    dsimp [lapTarget]
    exact div_pos (mul_pos hq (sq_pos_of_pos p.hν)) (by norm_num)
  have hconv : Tendsto E atTop (𝓝 0) := by
    simpa [E] using intervalDomain_minimal2_signal_energy_tendsto_zero
      p hm ha0 hb0 hgamma hbeta heq huBar hvLower hchi hthreshold
        huv hmass hupper hfloor
  have henergyEventually : ∀ᶠ s : ℝ in atTop, E s < energyTarget :=
    hconv.eventually (Iio_mem_nhds henergyTarget)
  rcases eventually_atTop.1 henergyEventually with ⟨Te, hTe⟩
  let Tbase : ℝ := max (max T Te) 1
  obtain ⟨t, htbase, hlap⟩ :=
    intervalDomain_minimal2_exists_late_signal_lap_lt
      p ha0 hb0 hgamma hbeta heq huBar hvLower hchi hthreshold
        huv hupper hfloor (T := Tbase) hlapTarget
  have htT : T ≤ t :=
    (le_max_left T Te).trans ((le_max_left (max T Te) 1).trans htbase)
  have htTe : Te ≤ t :=
    (le_max_right T Te).trans ((le_max_left (max T Te) 1).trans htbase)
  have htPos : 0 < t :=
    lt_of_lt_of_le zero_lt_one ((le_max_right (max T Te) 1).trans htbase)
  have henergy : E t < energyTarget := hTe t htTe
  have hH : 0 < t + 1 := by linarith
  have helliptic : p.ν ^ 2 * L2 t ≤
      2 * p.μ * E t + 2 * Lap2 t := by
    simpa [E, L2, Lap2] using intervalDomain_minimal_signal_elliptic_l2
      hgamma heq (huv.classical (t + 1) hH)
        (⟨htPos, by linarith⟩ : t ∈ Ioo (0 : ℝ) (t + 1))
  have henergyScaled : 2 * p.μ * E t < q * p.ν ^ 2 / 4 := by
    have hmul := mul_lt_mul_of_pos_left henergy
      (mul_pos (by norm_num : (0 : ℝ) < 2) p.hμ)
    have hrewrite : 2 * p.μ * energyTarget = q * p.ν ^ 2 / 4 := by
      dsimp [energyTarget]
      field_simp [ne_of_gt p.hμ]
      ring
    rw [hrewrite] at hmul
    exact hmul
  have hlapScaled : 2 * Lap2 t < q * p.ν ^ 2 / 4 := by
    have hmul := mul_lt_mul_of_pos_left hlap (by norm_num : (0 : ℝ) < 2)
    have hrewrite : 2 * lapTarget = q * p.ν ^ 2 / 4 := by
      dsimp [lapTarget]
      ring
    simpa [Lap2, hrewrite] using hmul
  have hrhs : 2 * p.μ * E t + 2 * Lap2 t < p.ν ^ 2 * q := by
    have hsum := add_lt_add henergyScaled hlapScaled
    nlinarith
  have hscaled : p.ν ^ 2 * L2 t < p.ν ^ 2 * q :=
    helliptic.trans_lt hrhs
  have hnuSq : 0 < p.ν ^ 2 := sq_pos_of_pos p.hν
  have hL2 : L2 t < q :=
    (mul_lt_mul_iff_of_pos_left hnuSq).mp hscaled
  exact ⟨t, htT, by simpa [L2] using hL2⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The signal-energy slices from the second minimal formula branch enter
every weak supremum neighborhood at arbitrarily late positive times. -/
theorem intervalDomain_minimal2_exists_late_supClose
    (p : CM2Params) (hm : p.m = 1)
    (ha0 : p.a = 0) (hb0 : p.b = 0) (hgamma : p.γ = 1)
    (hbeta : 1 ≤ p.β) {uStar vStar uBar vLower : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (huBar : 0 < uBar) (hvLower : 0 ≤ vLower)
    (hchi : 0 < p.χ₀)
    (hthreshold : p.χ₀ < chiMinimal2Formula p uBar vLower)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomain p u v)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomain u uStar)
    (hupper : ∀ᶠ t : ℝ in atTop,
      intervalDomain.supNorm (u t) ≤ uBar)
    (hfloor : ∀ᶠ t : ℝ in atTop,
      ∀ x : intervalDomainPoint, vLower ≤ v t x)
    {T eps : ℝ} (heps : 0 < eps) :
    ∃ t, T ≤ t ∧
      SupCloseToConstant intervalDomain (u t) uStar eps := by
  have hlate : ∀ {T q : ℝ}, 0 < q →
      ∃ t, T ≤ t ∧
        chemotaxisThetaDissipation intervalDomain uStar 1 (u t) < q := by
    intro T q hq
    obtain ⟨t, ht, hsmall⟩ := intervalDomain_minimal2_exists_late_l2_lt
      p hm ha0 hb0 hgamma hbeta heq huBar hvLower hchi hthreshold
        huv hmass hupper hfloor hq
    refine ⟨t, ht, ?_⟩
    unfold chemotaxisThetaDissipation
    simp only [Real.rpow_one]
    change intervalDomainIntegral
      (fun x => (u t x - uStar) * (u t x - uStar)) < q
    unfold intervalDomainIntegral
    calc
      (∫ y in (0 : ℝ)..1,
          intervalDomainLift
            (fun x => (u t x - uStar) * (u t x - uStar)) y) =
          ∫ y in (0 : ℝ)..1,
            (intervalDomainLift (u t) y - uStar) ^ 2 := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
        simp [intervalDomainLift, hy, pow_two]
      _ < q := hsmall
  exact intervalDomain_exists_late_supClose_of_thetaDissipation_slices
    p hm heq.u_pos (by norm_num) huv hlate heps
end
end Chemotaxis.Paper3
end

section
open Filter MeasureTheory Set Topology
open scoped Topology Interval
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainEnergyStep
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On a positive mass-constrained slice lying below `uBar`, the entropy
gradient controls `π²` times the squared `L²` distance to the conserved mean. -/
theorem intervalDomain_minimal_weightedGradient_ge_l2_sharp
    {p : CM2Params} {T t uStar uBar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (huBar : 0 < uBar)
    (hmass : intervalDomain.integral (u t) = uStar)
    (hupper : ∀ x : intervalDomainPoint, u t x ≤ uBar) :
    Real.pi ^ 2 * uBar ^ (-2 : ℝ) *
        (∫ y in (0 : ℝ)..1,
          (intervalDomainLift (u t) y - uStar) ^ 2) ≤
      intervalDomainLpWeightedGradientDissipation 0 u t := by
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let Ux : ℝ → ℝ := deriv U
  let g : ℝ → ℝ := fun y => U y ^ (-2 : ℝ) * Ux y ^ 2
  have ht : t ∈ Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hU2 : ContDiffOn ℝ 2 U (Icc (0 : ℝ) 1) := by
    simpa [U] using (hsol.regularity.2.2.2.2.1 t ht).1.1
  have hUcont : ContinuousOn U (Icc (0 : ℝ) 1) := hU2.continuousOn
  have hUxcont : ContinuousOn Ux (Icc (0 : ℝ) 1) := by
    dsimp [Ux]
    exact (deriv_lift_contDiffOn_one_Icc hU2
      (derivWithin_left_zero hsol ht0 htT u (Or.inl rfl))
      (derivWithin_right_zero hsol ht0 htT u (Or.inl rfl))).continuousOn
  have hUpos : ∀ y ∈ Icc (0 : ℝ) 1, 0 < U y := by
    intro y hy
    simpa [U] using solution_lift_pos_Icc hsol ht y hy
  have hUupper : ∀ y ∈ Icc (0 : ℝ) 1, U y ≤ uBar := by
    intro y hy
    simpa [U, intervalDomainLift, hy] using
      hupper (⟨y, hy⟩ : intervalDomainPoint)
  have hUxSqInt : IntervalIntegrable (fun y => Ux y ^ 2) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    have hsimpa := hUxcont.pow 2; simp only [zero_le_one, uIcc_of_le] at hsimpa ⊢; exact hsimpa
  have hgcont : ContinuousOn g (Icc (0 : ℝ) 1) := by
    dsimp [g]
    exact (hUcont.rpow_const
      (fun y hy => Or.inl (ne_of_gt (hUpos y hy)))).mul (hUxcont.pow 2)
  have hgint : IntervalIntegrable g volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le zero_le_one] using hgcont
  have hcoeff : 0 ≤ uBar ^ (-2 : ℝ) :=
    Real.rpow_nonneg huBar.le _
  have hpoincare := intervalDomain_classicalSlice_poincare_sharp
    hsol ht0 htT hmass
  have hweight : ∀ y ∈ Icc (0 : ℝ) 1,
      uBar ^ (-2 : ℝ) * Ux y ^ 2 ≤ g y := by
    intro y hy
    have hpow : uBar ^ (-2 : ℝ) ≤ U y ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (hUpos y hy) (hUupper y hy) (by norm_num)
    exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  have hG := intervalDomain_lpGradient_zero_eq_integral hsol ht0 htT
  calc
    Real.pi ^ 2 * uBar ^ (-2 : ℝ) *
          (∫ y in (0 : ℝ)..1, (U y - uStar) ^ 2) =
        uBar ^ (-2 : ℝ) *
          (Real.pi ^ 2 * ∫ y in (0 : ℝ)..1, (U y - uStar) ^ 2) := by ring
    _ ≤ uBar ^ (-2 : ℝ) *
          (∫ y in (0 : ℝ)..1, Ux y ^ 2) :=
      mul_le_mul_of_nonneg_left (by simpa [U, Ux] using hpoincare) hcoeff
    _ = ∫ y in (0 : ℝ)..1, uBar ^ (-2 : ℝ) * Ux y ^ 2 := by
      rw [intervalIntegral.integral_const_mul]
    _ ≤ ∫ y in (0 : ℝ)..1, g y := by
      exact intervalIntegral.integral_mono_on (by norm_num)
        (hUxSqInt.const_mul _) hgint hweight
    _ = intervalDomainLpWeightedGradientDissipation 0 u t := by
      simpa [g, U, Ux] using hG.symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The third entry of `chiMinimal1Formula p lambdaStar …` makes the entropy
coefficient with Poincaré constant `lambdaStar` strictly positive. -/
theorem minimal1EntropyCoefficientAt_pos_of_chi_lt
    (p : CM2Params) {lambdaStar uStar uBar vLower : ℝ}
    (hlambda : 0 < lambdaStar)
    (huStar : 0 < uStar) (huBar : 0 < uBar) (hvLower : 0 ≤ vLower)
    (hχpos : 0 < p.χ₀)
    (hχ : p.χ₀ < chiMinimal1Formula p lambdaStar uStar uBar vLower) :
    0 < minimal1EntropyCoefficientAt p lambdaStar uStar uBar vLower := by
  set S : ℝ := minimalPowerSlope p uStar uBar with hSdef
  set B : ℝ := (1 + vLower) ^ p.β with hBdef
  set R : ℝ := Real.sqrt (p.μ * lambdaStar) with hRdef
  have hS : 0 < S := by
    simpa [hSdef] using minimalPowerSlope_pos p huStar huBar
  have hbase : 0 < 1 + vLower := by linarith
  have hB : 0 < B := by
    simpa [hBdef] using Real.rpow_pos_of_pos hbase p.β
  have hGamma : GammaMinimalFormula p.γ uStar uBar = S * uBar := by
    simpa [hSdef] using GammaMinimalFormula_eq_slope_mul p huBar
  have hR : 0 < R := Real.sqrt_pos.mpr (mul_pos p.hμ hlambda)
  have hRsq : R ^ 2 = p.μ * lambdaStar :=
    Real.sq_sqrt (mul_pos p.hμ hlambda).le
  have hden : 0 < p.ν * (S * uBar) :=
    mul_pos p.hν (mul_pos hS huBar)
  have hthird : p.χ₀ < 2 * R * B / (p.ν * (S * uBar)) := by
    have h := hχ.trans_le (min_le_right
      (min (chiBeta p / 2) (Real.sqrt (chiBeta p)))
      (2 * Real.sqrt (p.μ * lambdaStar) * (1 + vLower) ^ p.β /
        (p.ν * GammaMinimalFormula p.γ uStar uBar)))
    rw [hGamma] at h
    exact h
  have hmul : p.χ₀ * (p.ν * (S * uBar)) < 2 * R * B :=
    (lt_div_iff₀ hden).mp hthird
  have hleft : 0 < p.χ₀ * (p.ν * (S * uBar)) :=
    mul_pos hχpos hden
  have hsq :
      p.χ₀ ^ 2 * p.ν ^ 2 * S ^ 2 * uBar ^ 2 <
        4 * (p.μ * lambdaStar) * B ^ 2 := by
    have hsquare :
        (p.χ₀ * (p.ν * (S * uBar))) ^ 2 < (2 * R * B) ^ 2 := by
      nlinarith [sq_nonneg (2 * R * B - p.χ₀ * (p.ν * (S * uBar)))]
    have hexpand : (2 * R * B) ^ 2 = 4 * R ^ 2 * B ^ 2 := by ring
    rw [hexpand, hRsq] at hsquare
    nlinarith [hsquare]
  have hD : 0 < 4 * p.μ * B ^ 2 :=
    mul_pos (mul_pos (by norm_num) p.hμ) (sq_pos_of_pos hB)
  have huSq : 0 < uBar ^ 2 := sq_pos_of_pos huBar
  have hquot :
      p.χ₀ ^ 2 * p.ν ^ 2 * S ^ 2 / (4 * p.μ * B ^ 2) <
        lambdaStar / uBar ^ 2 := by
    rw [div_lt_div_iff₀ hD huSq]
    nlinarith [hsq]
  have huNegTwo : uBar ^ (-2 : ℝ) = 1 / uBar ^ 2 := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num,
      Real.rpow_neg huBar.le, Real.rpow_two]
    rw [one_div]
  unfold minimal1EntropyCoefficientAt
  rw [huNegTwo, mul_one_div, ← hSdef, ← hBdef]
  exact mul_pos (div_pos huStar (by norm_num)) (sub_pos.mpr hquot)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Section 8.1 entropy slope with the sharp Poincaré constant on every
classical slice in the eventual upper/lower box carrying the conserved mass. -/
theorem intervalDomain_entropySlope_le_minimal1CoefficientAt_sharp
    {p : CM2Params} {T t uStar vStar uBar vLower : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hm : p.m = 1) (hb0 : p.b = 0)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (huBar : 0 < uBar) (huStarBar : uStar ≤ uBar)
    (hmass : intervalDomain.integral (u t) = uStar)
    (hupper : ∀ x : intervalDomainPoint, u t x ≤ uBar)
    (hvLower : 0 ≤ vLower)
    (hVfloor : ∀ x : intervalDomainPoint, vLower ≤ v t x) :
    intervalDomain.integral (fun x =>
        (1 - uStar / u t x) * intervalDomain.timeDeriv u t x) ≤
      -minimal1EntropyCoefficientAt p (Real.pi ^ 2) uStar uBar vLower *
        (∫ y in (0 : ℝ)..1,
          (intervalDomainLift (u t) y - uStar) ^ 2) := by
  let hsolM := isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one p hm hsol
  let L2 : ℝ := ∫ y in (0 : ℝ)..1,
    (intervalDomainLift (u t) y - uStar) ^ 2
  let G : ℝ := intervalDomainLpWeightedGradientDissipation 0 u t
  let W : ℝ := ∫ y in (0 : ℝ)..1,
    (deriv (intervalDomainLift (v t)) y) ^ 2 *
      (1 + intervalDomainLift (v t) y) ^ (-2 * p.β)
  let P : ℝ := ∫ y in (0 : ℝ)..1,
    (intervalDomainLift (u t) y ^ p.γ - uStar ^ p.γ) ^ 2
  let S : ℝ := minimalPowerSlope p uStar uBar
  have hid := intervalDomain_entropySlope_identity
    hm hsol ht0 htT heq
  have hyoung := intervalDomain_entropyDiffusionChemotaxis_half_young
    hm hsolM ht0 htT heq.u_pos
  have hgradient := intervalDomain_minimal_weightedGradient_ge_l2_sharp
    hsolM ht0 htT huBar hmass hupper
  have hell := intervalDomain_persistentWeightedElliptic_gradient_estimate
    hsolM ht0 htT heq hvLower hVfloor
  have hpower := intervalDomain_minimal_powerDifference_integral_le
    hsol ht0 htT heq.u_pos huStarBar hupper
  change Real.pi ^ 2 * uBar ^ (-2 : ℝ) * L2 ≤ G at hgradient
  change W ≤
    p.ν ^ 2 / (4 * p.μ * (1 + vLower) ^ (2 * p.β)) * P at hell
  change P ≤ S ^ 2 * L2 at hpower
  have hneg := mul_le_mul_of_nonpos_left hgradient
    (show -(uStar / 2) ≤ 0 by linarith [heq.u_pos])
  have hchemScale : 0 ≤ p.χ₀ ^ 2 * uStar / 2 :=
    div_nonneg (mul_nonneg (sq_nonneg _) heq.u_pos.le) (by norm_num)
  have hellScaled := mul_le_mul_of_nonneg_left hell hchemScale
  have hellCoeff : 0 ≤
      p.χ₀ ^ 2 * uStar / 2 *
        (p.ν ^ 2 / (4 * p.μ * (1 + vLower) ^ (2 * p.β))) := by
    have hden : 0 < 4 * p.μ * (1 + vLower) ^ (2 * p.β) :=
      mul_pos (mul_pos (by norm_num) p.hμ)
        (Real.rpow_pos_of_pos (by linarith : 0 < 1 + vLower) _)
    exact mul_nonneg hchemScale (div_nonneg (sq_nonneg _) hden.le)
  have hpowerScaled := mul_le_mul_of_nonneg_left hpower hellCoeff
  have hbase : 0 ≤ 1 + vLower := by linarith
  have hB2 :
      (1 + vLower) ^ (2 * p.β) = ((1 + vLower) ^ p.β) ^ 2 := by
    rw [← Real.rpow_mul_natCast hbase p.β 2]
    congr 1
    ring
  calc
    intervalDomain.integral (fun x =>
        (1 - uStar / u t x) * intervalDomain.timeDeriv u t x) =
        -uStar * G + p.χ₀ * uStar *
            Chemotaxis.Paper2.IntervalDomainM.lpSignedCrossIntegralM p 0 u v t -
          p.b * chemotaxisThetaDissipation intervalDomain uStar p.α (u t) := by
      simpa [G] using hid
    _ ≤ -(uStar / 2) * G + p.χ₀ ^ 2 * uStar / 2 * W := by
      rw [hb0]
      simpa [G, W] using hyoung
    _ ≤ -(uStar / 2) * (Real.pi ^ 2 * uBar ^ (-2 : ℝ) * L2) +
          p.χ₀ ^ 2 * uStar / 2 * W := by
      have h := add_le_add_right hneg (p.χ₀ ^ 2 * uStar / 2 * W)
      simpa [add_comm] using h
    _ ≤ -(uStar / 2) * (Real.pi ^ 2 * uBar ^ (-2 : ℝ) * L2) +
          p.χ₀ ^ 2 * uStar / 2 *
            (p.ν ^ 2 /
              (4 * p.μ * (1 + vLower) ^ (2 * p.β)) * P) :=
      by
        have h := add_le_add_left hellScaled
          (-(uStar / 2) * (Real.pi ^ 2 * uBar ^ (-2 : ℝ) * L2))
        simpa [mul_assoc, add_comm] using h
    _ ≤ -(uStar / 2) * (Real.pi ^ 2 * uBar ^ (-2 : ℝ) * L2) +
          p.χ₀ ^ 2 * uStar / 2 *
            (p.ν ^ 2 /
              (4 * p.μ * (1 + vLower) ^ (2 * p.β)) *
                (S ^ 2 * L2)) := by
      have h := add_le_add_left hpowerScaled
        (-(uStar / 2) * (Real.pi ^ 2 * uBar ^ (-2 : ℝ) * L2))
      simpa [mul_assoc, add_comm] using h
    _ = -minimal1EntropyCoefficientAt p (Real.pi ^ 2) uStar uBar vLower * L2 := by
      rw [hB2]
      unfold minimal1EntropyCoefficientAt
      dsimp [S]
      ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- With the sharp threshold, every bounded physical-mass orbit in the eventual
box has arbitrarily late slices with small squared `L²` distance to its mean. -/
theorem intervalDomain_minimal1_exists_late_l2_lt_sharp
    (p : CM2Params) (hm : p.m = 1) (hb0 : p.b = 0)
    {uStar vStar uBar vLower : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (huBar : 0 < uBar) (hvLower : 0 ≤ vLower)
    (hχpos : 0 < p.χ₀)
    (hχ : p.χ₀ < chiMinimal1Formula p (Real.pi ^ 2) uStar uBar vLower)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomain p u v)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomain u uStar)
    (hupper : ∀ᶠ t : ℝ in atTop,
      intervalDomain.supNorm (u t) ≤ uBar)
    (hfloor : ∀ᶠ t : ℝ in atTop,
      ∀ x : intervalDomainPoint, vLower ≤ v t x)
    {T q : ℝ} (hq : 0 < q) :
    ∃ t, T ≤ t ∧
      (∫ y in (0 : ℝ)..1,
        (intervalDomainLift (u t) y - uStar) ^ 2) < q := by
  let c := minimal1EntropyCoefficientAt p (Real.pi ^ 2) uStar uBar vLower
  have hc : 0 < c := by
    simpa [c] using minimal1EntropyCoefficientAt_pos_of_chi_lt
      p (by positivity : (0 : ℝ) < Real.pi ^ 2) heq.u_pos huBar hvLower hχpos hχ
  rcases eventually_atTop.1 hupper with ⟨Tu, hTu⟩
  rcases eventually_atTop.1 hfloor with ⟨Tv, hTv⟩
  let Tbase : ℝ := max (max Tu Tv) (max T 1)
  have hTbase : 0 < Tbase :=
    lt_of_lt_of_le zero_lt_one
      ((le_max_right T 1).trans (le_max_right (max Tu Tv) (max T 1)))
  have hTle : T ≤ Tbase :=
    (le_max_left T 1).trans (le_max_right (max Tu Tv) (max T 1))
  have hTuLe : Tu ≤ Tbase :=
    (le_max_left Tu Tv).trans (le_max_left (max Tu Tv) (max T 1))
  have hTvLe : Tv ≤ Tbase :=
    (le_max_right Tu Tv).trans (le_max_left (max Tu Tv) (max T 1))
  obtain ⟨t, htbase, htSmall⟩ :=
    exists_late_dissipation_lt_of_nonnegative_energy_on_Ici
      (E := fun s => chemotaxisEntropyFunctional intervalDomain 1 uStar u s)
      (D := fun s => ∫ y in (0 : ℝ)..1,
        (intervalDomainLift (u s) y - uStar) ^ 2)
      (slope := fun s => intervalDomain.integral (fun x =>
        (1 - uStar / u s x) * intervalDomain.timeDeriv u s x))
      hc hTbase hq
      (fun s hs =>
        intervalDomain_chemotaxisEntropyFunctional_nonneg_of_positiveGlobalBoundedSolution
          (by norm_num) heq.u_pos huv hs)
      (intervalDomain_strong1Entropy_hasDerivAt p heq huv)
      (fun s hs => by
        have hs0 : 0 < s := lt_of_lt_of_le hTbase hs
        have hH : 0 < s + 1 := by linarith
        have hsH : s < s + 1 := by linarith
        let hsol := huv.classical (s + 1) hH
        have hsup : intervalDomain.supNorm (u s) ≤ uBar :=
          hTu s (hTuLe.trans hs)
        have hVfloor : ∀ x : intervalDomainPoint, vLower ≤ v s x :=
          hTv s (hTvLe.trans hs)
        have hmassS : intervalDomain.integral (u s) = uStar := by
          simpa [intervalDomain] using hmass s hs0
        have huStarBar : uStar ≤ uBar := by
          have hmassSup := intervalDomain_classicalSolution_mass_le_supNorm
            hsol (⟨hs0, hsH⟩ : s ∈ Ioo (0 : ℝ) (s + 1))
          rw [hmassS] at hmassSup
          exact hmassSup.trans hsup
        have hpointUpper : ∀ x : intervalDomainPoint, u s x ≤ uBar := by
          intro x
          have hx :=
            IntervalChiNegH1PhysicalResolverSupBounds.intervalDomainLift_le_supNorm_of_classical
              hsol (⟨hs0, hsH⟩ : s ∈ Ioo (0 : ℝ) (s + 1)) x.property
          have hx' : u s x ≤ intervalDomain.supNorm (u s) := by
            simpa [intervalDomainLift, x.property] using hx
          exact hx'.trans hsup
        exact intervalDomain_entropySlope_le_minimal1CoefficientAt_sharp
          hm hb0 hsol hs0 hsH heq huBar huStarBar hmassS
            hpointUpper hvLower hVfloor)
  exact ⟨t, hTle.trans htbase, htSmall⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- With the sharp threshold, the entropy slices enter every weak supremum
neighborhood at arbitrarily late positive times. -/
theorem intervalDomain_minimal1_exists_late_supClose_sharp
    (p : CM2Params) (hm : p.m = 1) (hb0 : p.b = 0)
    {uStar vStar uBar vLower : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (huBar : 0 < uBar) (hvLower : 0 ≤ vLower)
    (hχpos : 0 < p.χ₀)
    (hχ : p.χ₀ < chiMinimal1Formula p (Real.pi ^ 2) uStar uBar vLower)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomain p u v)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomain u uStar)
    (hupper : ∀ᶠ t : ℝ in atTop,
      intervalDomain.supNorm (u t) ≤ uBar)
    (hfloor : ∀ᶠ t : ℝ in atTop,
      ∀ x : intervalDomainPoint, vLower ≤ v t x)
    {T eps : ℝ} (heps : 0 < eps) :
    ∃ t, T ≤ t ∧
      SupCloseToConstant intervalDomain (u t) uStar eps := by
  have hlate : ∀ {T q : ℝ}, 0 < q →
      ∃ t, T ≤ t ∧
        chemotaxisThetaDissipation intervalDomain uStar 1 (u t) < q := by
    intro T q hq
    obtain ⟨t, ht, hsmall⟩ := intervalDomain_minimal1_exists_late_l2_lt_sharp
      p hm hb0 heq huBar hvLower hχpos hχ huv hmass hupper hfloor hq
    refine ⟨t, ht, ?_⟩
    unfold chemotaxisThetaDissipation
    simp only [Real.rpow_one]
    change intervalDomainIntegral
      (fun x => (u t x - uStar) * (u t x - uStar)) < q
    unfold intervalDomainIntegral
    calc
      (∫ y in (0 : ℝ)..1,
          intervalDomainLift
            (fun x => (u t x - uStar) * (u t x - uStar)) y) =
          ∫ y in (0 : ℝ)..1,
            (intervalDomainLift (u t) y - uStar) ^ 2 := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
        simp [intervalDomainLift, hy, pow_two]
      _ < q := hsmall
  exact intervalDomain_exists_late_supClose_of_thetaDissipation_slices
    p hm heq.u_pos (by norm_num) huv hlate heps
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Filter Topology Set
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The second minimal formula branch, evaluated at the canonical constants
produced by the interval estimates, supplies one basin-entry slice and then
the mass-constrained Stage B exponential bound. -/
theorem intervalDomain_minimal2_eventualC1
    (p : CM2Params) (hN : p.N = 1)
    (hm : p.m = 1) (ha0 : p.a = 0) (hb0 : p.b = 0)
    (hgamma : p.γ = 1) (hbeta : 1 ≤ p.β)
    {uStar : ℝ} (huStar : 0 < uStar)
    (hchi : 0 < p.χ₀)
    (hthreshold : p.χ₀ < chiMinimal2Formula p
      (intervalDomainMinimalEventualBoxConstants p uStar).1
      (intervalDomainMinimalEventualBoxConstants p uStar).2)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomain p u v)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomain u uStar) :
    ∃ C > 0, ∃ rate > 0, ∃ t₀ > 0,
      EventualExponentialC1ConvergenceWith intervalDomain
        intervalDomainSectorialStabilityNorms u v
          (minimalEquilibrium p uStar).1
          (minimalEquilibrium p uStar).2 C rate t₀ := by
  let eq := minimalEquilibrium p uStar
  let constants := intervalDomainMinimalEventualBoxConstants p uStar
  let uBar := constants.1
  let vLower := constants.2
  have heq : Paper3ConstantEquilibrium p eq.1 eq.2 := by
    simpa [eq] using paper3ConstantEquilibrium_minimal
      p ha0 hb0 uStar huStar
  have hcond : MinimalGlobalStabilityFormulaCondition p uStar uBar vLower :=
    Or.inr ⟨hgamma, hchi,
      by simpa [uBar, vLower, constants] using hthreshold⟩
  have hchiBeta : p.χ₀ < chiBeta p :=
    hcond.chi_lt_chiBeta hbeta
  have hbox := intervalDomainMinimalEventualBoxConstants_spec
    p hm ha0 hb0 hbeta hchi hchiBeta huStar
  change IntervalDomainMinimalEventualBox p uStar uBar vLower at hbox
  rcases hbox with ⟨huBar, hvLower, hboxes⟩
  have hstable : LinearlyStable unitIntervalNeumannSpectrum p eq.1 eq.2 := by
    simpa [eq] using hcond.linearlyStable_unitInterval
      p hN hm hbeta huStar
  obtain ⟨gap, _hgapPos, hgap⟩ :=
    unitIntervalLinearMassSpectralGap_of_linearlyStable p heq hstable
  obtain ⟨hupper, hfloor⟩ := hboxes u v huv hmass
  let sigma : ℝ := 7 / 8
  have hsigmaStrong : 3 / 4 < sigma := by
    norm_num [sigma]
  have hsigma1 : sigma < 1 := by
    norm_num [sigma]
  let witness := intervalDomainMassSupToStrongBasinEntry
    p hsigmaStrong hsigma1 hm ha0 hb0 heq hgap
  let delta : ℝ := Classical.choose witness
  have hdelta : 0 < delta := (Classical.choose_spec witness).1
  obtain ⟨tau, htauOne, hclose⟩ :=
    intervalDomain_minimal2_exists_late_supClose
      p hm ha0 hb0 hgamma hbeta heq huBar hvLower.le hchi
        (by simpa [uBar, vLower, constants] using hthreshold)
          huv hmass hupper hfloor (T := (1 : ℝ)) hdelta
  have htau : 0 < tau := lt_of_lt_of_le zero_lt_one htauOne
  simpa [eq] using
    (intervalDomain_minimal_eventualC1_of_supCloseSlice_of_massGap
      p hm ha0 hb0 heq hgap huv hmass htau
        (by simpa [sigma, witness, delta] using hclose))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Unconditional second formula branch of faithful eventual Theorem 2.5 on
the concrete one-dimensional `m = 1`, `γ = 1` minimal equation. -/
theorem
    intervalDomain_eventuallyGloballyExponentiallyStableMinimal_minimal2
    (p : CM2Params) (hN : p.N = 1)
    (hm : p.m = 1) (ha0 : p.a = 0) (hb0 : p.b = 0)
    (hgamma : p.γ = 1) (hbeta : 1 ≤ p.β)
    {uStar : ℝ} (huStar : 0 < uStar)
    (hchi : 0 < p.χ₀)
    (hthreshold : p.χ₀ < chiMinimal2Formula p
      (intervalDomainMinimalEventualBoxConstants p uStar).1
      (intervalDomainMinimalEventualBoxConstants p uStar).2) :
    EventuallyGloballyExponentiallyStableMinimal intervalDomain p
      intervalDomainSectorialStabilityNorms
        (minimalEquilibrium p uStar).1
        (minimalEquilibrium p uStar).2 := by
  have hproduce : ∀ u v : ℝ → intervalDomainPoint → ℝ,
      PositiveGlobalBoundedSolution intervalDomain p u v →
      HasEquilibriumMassOnPositiveTimes intervalDomain u uStar →
      ∃ C > 0, ∃ rate > 0, ∃ t₀ > 0,
        EventualExponentialC1ConvergenceWith intervalDomain
          intervalDomainSectorialStabilityNorms u v
            (minimalEquilibrium p uStar).1
            (minimalEquilibrium p uStar).2 C rate t₀ := by
    intro u v huv hmass
    exact intervalDomain_minimal2_eventualC1
      p hN hm ha0 hb0 hgamma hbeta huStar hchi hthreshold huv hmass
  refine ⟨?_, hproduce⟩
  intro u v huv hmass
  obtain ⟨C, hC, rate, hrate, t₀, ht₀, hbound⟩ :=
    hproduce u v huv hmass
  exact intervalDomain_uniformConvergesInSup_of_eventualExponentialC1
    hrate hbound
end
end Chemotaxis.Paper3
end

section
open Filter Topology Set
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The first minimal formula branch with the sharp third entry, at the
canonical eventual box constants, gives eventual exponential `C¹` convergence
of every bounded orbit with the equilibrium mass. -/
theorem intervalDomain_minimal1_eventualC1_sharp
    (p : CM2Params) (hN : p.N = 1)
    (hm : p.m = 1) (ha0 : p.a = 0) (hb0 : p.b = 0)
    (hbeta : 1 ≤ p.β) {uStar : ℝ} (huStar : 0 < uStar)
    (hchi : 0 < p.χ₀)
    (hthreshold : p.χ₀ < chiMinimal1Formula p (Real.pi ^ 2) uStar
      (intervalDomainMinimalEventualBoxConstants p uStar).1
      (intervalDomainMinimalEventualBoxConstants p uStar).2)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomain p u v)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomain u uStar) :
    ∃ C > 0, ∃ rate > 0, ∃ t₀ > 0,
      EventualExponentialC1ConvergenceWith intervalDomain
        intervalDomainSectorialStabilityNorms u v
          (minimalEquilibrium p uStar).1
          (minimalEquilibrium p uStar).2 C rate t₀ := by
  let eq := minimalEquilibrium p uStar
  let constants := intervalDomainMinimalEventualBoxConstants p uStar
  let uBar := constants.1
  let vLower := constants.2
  have heq : Paper3ConstantEquilibrium p eq.1 eq.2 := by
    simpa [eq] using paper3ConstantEquilibrium_minimal
      p ha0 hb0 uStar huStar
  have hhalf : p.χ₀ < chiBeta p / 2 :=
    hthreshold.trans_le
      ((chiMinimal1Formula_le_min_half_sqrt p (Real.pi ^ 2) uStar
        (intervalDomainMinimalEventualBoxConstants p uStar).1
        (intervalDomainMinimalEventualBoxConstants p uStar).2).trans
        (min_le_left _ _))
  have hchiBeta : p.χ₀ < chiBeta p :=
    chi_lt_chiBeta_of_lt_chiMinimal1Formula p hbeta hthreshold
  have hbox := intervalDomainMinimalEventualBoxConstants_spec
    p hm ha0 hb0 hbeta hchi hchiBeta huStar
  change IntervalDomainMinimalEventualBox p uStar uBar vLower at hbox
  rcases hbox with ⟨huBar, hvLower, hboxes⟩
  have hstable : LinearlyStable unitIntervalNeumannSpectrum p eq.1 eq.2 := by
    simpa [eq] using
      minimalEquilibrium_linearlyStable_of_chi_lt_paperCriticalSensitivity_neumann
        unitIntervalNeumannSpectrum p
        unitIntervalNeumannSpectrum_hasNeumannSpectrum huStar
        (hhalf.trans_le
          (chiBeta_half_le_paperCriticalSensitivity_minimal_unitInterval
            p hN hm hbeta huStar))
  obtain ⟨gap, _hgapPos, hgap⟩ :=
    unitIntervalLinearMassSpectralGap_of_linearlyStable p heq hstable
  obtain ⟨hupper, hfloor⟩ := hboxes u v huv hmass
  let sigma : ℝ := 7 / 8
  have hsigmaStrong : 3 / 4 < sigma := by
    norm_num [sigma]
  have hsigma1 : sigma < 1 := by
    norm_num [sigma]
  let witness := intervalDomainMassSupToStrongBasinEntry
    p hsigmaStrong hsigma1 hm ha0 hb0 heq hgap
  let delta : ℝ := Classical.choose witness
  have hdelta : 0 < delta := (Classical.choose_spec witness).1
  obtain ⟨tau, htauOne, hclose⟩ :=
    intervalDomain_minimal1_exists_late_supClose_sharp
      p hm hb0 heq huBar hvLower.le hchi
        (by (exact hthreshold))
          huv hmass hupper hfloor (T := (1 : ℝ)) hdelta
  have htau : 0 < tau := lt_of_lt_of_le zero_lt_one htauOne
  simpa [eq] using
    (intervalDomain_minimal_eventualC1_of_supCloseSlice_of_massGap
      p hm ha0 hb0 heq hgap huv hmass htau
        (by simpa [sigma, witness, delta] using hclose))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- First formula branch of eventual Theorem 2.5 on the concrete
one-dimensional `m = 1` minimal equation, with the sharp third entry
`2 √(μ π²) (1 + v̲₀)^β / (ν Γ_γ)`. -/
theorem
    intervalDomain_eventuallyGloballyExponentiallyStableMinimal_minimal1_sharp
    (p : CM2Params) (hN : p.N = 1)
    (hm : p.m = 1) (ha0 : p.a = 0) (hb0 : p.b = 0)
    (hbeta : 1 ≤ p.β) {uStar : ℝ} (huStar : 0 < uStar)
    (hchi : 0 < p.χ₀)
    (hthreshold : p.χ₀ < chiMinimal1Formula p (Real.pi ^ 2) uStar
      (intervalDomainMinimalEventualBoxConstants p uStar).1
      (intervalDomainMinimalEventualBoxConstants p uStar).2) :
    EventuallyGloballyExponentiallyStableMinimal intervalDomain p
      intervalDomainSectorialStabilityNorms
        (minimalEquilibrium p uStar).1
        (minimalEquilibrium p uStar).2 := by
  have hproduce : ∀ u v : ℝ → intervalDomainPoint → ℝ,
      PositiveGlobalBoundedSolution intervalDomain p u v →
      HasEquilibriumMassOnPositiveTimes intervalDomain u uStar →
      ∃ C > 0, ∃ rate > 0, ∃ t₀ > 0,
        EventualExponentialC1ConvergenceWith intervalDomain
          intervalDomainSectorialStabilityNorms u v
            (minimalEquilibrium p uStar).1
            (minimalEquilibrium p uStar).2 C rate t₀ := by
    intro u v huv hmass
    exact intervalDomain_minimal1_eventualC1_sharp
      p hN hm ha0 hb0 hbeta huStar hchi hthreshold huv hmass
  refine ⟨?_, hproduce⟩
  intro u v huv hmass
  obtain ⟨C, hC, rate, hrate, t₀, ht₀, hbound⟩ :=
    hproduce u v huv hmass
  exact intervalDomain_uniformConvergesInSup_of_eventualExponentialC1
    hrate hbound
end
end Chemotaxis.Paper3
end

open Filter Topology Set
open Chemotaxis
open Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint

theorem solution
    (p : CM2Params) (hN : p.N = 1) :
    Theorem_2_5_EventualGlobalStabilityFormulaAt intervalDomain p
      intervalDomainSectorialStabilityNorms (Real.pi ^ 2)
      (fun uStar =>
        (intervalDomainMinimalEventualBoxConstants p uStar).1)
      (fun uStar =>
        (intervalDomainMinimalEventualBoxConstants p uStar).2) := by
  intro ha0 hb0 hm hbeta uStar huStar
  dsimp
  intro hcond
  rcases hcond with hcond | hcond
  · exact
      intervalDomain_eventuallyGloballyExponentiallyStableMinimal_minimal1_sharp
        p hN hm ha0 hb0 hbeta huStar hcond.1 hcond.2
  · exact
      intervalDomain_eventuallyGloballyExponentiallyStableMinimal_minimal2
        p hN hm ha0 hb0 hcond.1 hbeta huStar hcond.2.1 hcond.2.2
