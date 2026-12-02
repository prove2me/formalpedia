-- Prove2me | solution 1 for GeoRobustLearn.fact_5_8
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:04:38.372446+00:00
-- url     : https://prove2.me/submissions/9747f441-669d-4fa2-8f52-d31a4d1eecfb

import Definitions.hex_fc.hex_d2.Def_GeoRobustLearn_CertDefect

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GeoRobustLearn.Dev.Harnack

noncomputable def psi1 (y u : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (y * u - y ^ 2 / 2))

theorem measurable_psi1 (y : ℝ) : Measurable (psi1 y) := by
  unfold psi1; fun_prop

theorem map_shift_gauss (y : ℝ) :
    (gaussianReal 0 1).map (· + y) = (gaussianReal 0 1).withDensity (psi1 y) := by
  rw [gaussianReal_map_add_const, gaussianReal_of_var_ne_zero _ one_ne_zero,
    gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF 0 1) (measurable_psi1 y)]
  congr 1
  funext u
  simp only [gaussianPDF, gaussianPDFReal, psi1, Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_assoc (_ : ℝ) (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 2
  simp
  ring_nf

theorem lintegral_exp_gauss (t : ℝ) :
    ∫⁻ u, ENNReal.ofReal (Real.exp (t * u)) ∂gaussianReal 0 1 = ENNReal.ofReal (Real.exp (t ^ 2 / 2)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal t)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  congr 1
  have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
  simp only [mgf] at this
  simpa using this

theorem lintegral_pi_prod {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ u, ∏ i, f i (u i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  have hind := iIndepFun_pi (μ := μ) (X := f) (fun i => (hf i).aemeasurable)
  refine (lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ (fun (i : Fin n) (ω : Fin n → ℝ) => f i (ω i)) hind
    (fun i => (hf i).comp (measurable_pi_apply i))).trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (measurePreserving_eval μ i).lintegral_comp (hf i)

noncomputable def Psi {n : ℕ} (h : Fin n → ℝ) (u : Fin n → ℝ) : ℝ≥0∞ := ∏ i, psi1 (h i) (u i)

theorem measurable_Psi {n : ℕ} (h : Fin n → ℝ) : Measurable (Psi h) := by
  unfold Psi
  exact Finset.measurable_prod _ fun i _ => (measurable_psi1 (h i)).comp (measurable_pi_apply i)

theorem map_shift_pi {n : ℕ} (h : Fin n → ℝ) :
    (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map (fun u => u + h) =
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).withDensity (Psi h) := by
  have e1 : (fun u : Fin n → ℝ => u + h) = fun u i => ((fun x => x + h i) (u i)) := by
    funext u i; rfl
  rw [e1, Measure.pi_map_pi (fun i => (measurable_add_const (h i)).aemeasurable)]
  simp_rw [map_shift_gauss]
  haveI : ∀ i, SigmaFinite ((gaussianReal 0 1).withDensity (psi1 (h i))) := fun i => by
    rw [← map_shift_gauss]; infer_instance
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have : ∀ x : Fin n → ℝ, (Set.univ.pi s).indicator (Psi h) x =
      ∏ i, (s i).indicator (psi1 (h i)) (x i) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      unfold Psi
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (by simpa using hx i)]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [this]
  rw [lintegral_pi_prod (fun _ : Fin n => gaussianReal 0 1) _ (fun i => (measurable_psi1 (h i)).indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), lintegral_indicator (hs i)]

end GeoRobustLearn.Dev.Harnack
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GeoRobustLearn.Dev.Harnack

open GeoLipLearn.Agnostic GeoRobustLearn

theorem lintegral_Psi_sq {n : ℕ} (h : Fin n → ℝ) :
    ∫⁻ u, Psi h u ^ (2:ℝ) ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1) =
      ENNReal.ofReal (Real.exp (∑ i, h i ^ 2)) := by
  have e : ∀ u : Fin n → ℝ, Psi h u ^ (2:ℝ) = ∏ i, (psi1 (h i) (u i)) ^ (2:ℝ) := by
    intro u; unfold Psi; rw [← ENNReal.prod_rpow_of_nonneg (by norm_num)]
  simp_rw [e]
  rw [lintegral_pi_prod (fun _ : Fin n => gaussianReal 0 1) (fun i x => psi1 (h i) x ^ (2:ℝ))
    (fun i => (measurable_psi1 (h i)).pow_const _)]
  have e2 : ∀ i, ∫⁻ x, psi1 (h i) x ^ (2:ℝ) ∂gaussianReal 0 1 = ENNReal.ofReal (Real.exp (h i ^ 2)) := by
    intro i
    have : ∀ x, psi1 (h i) x ^ (2:ℝ) =
        ENNReal.ofReal (Real.exp (h i ^ 2 * -1)) * ENNReal.ofReal (Real.exp ((2 * h i) * x)) := by
      intro x
      unfold psi1
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ]
      congr 1
      simp only [← Real.exp_add]
      congr 1
      rw [← Real.exp_mul]
      congr 1
      ring
    simp_rw [this]
    rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_gauss, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add]
    congr 2
    ring
  simp_rw [e2]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum]

end GeoRobustLearn.Dev.Harnack
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GeoRobustLearn

open GeoLipLearn.Agnostic

theorem Dev.Harnack.gaussian_eq (n : ℕ) :
    gaussian n = (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map (WithLp.toLp 2) := by
  unfold gaussian
  exact (map_pi_eq_stdGaussian (ι := Fin n)).symm

theorem Dev.Harnack.sigma_pos {s : ℝ} (hs : 0 < s) : 0 < sigma s := by
  unfold sigma
  apply Real.sqrt_pos.2
  have : Real.exp (-2 * s) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  linarith

theorem Dev.Harnack.rho_le {s : ℝ} (hs : 0 < s) : rho s ≤ 1 := by
  unfold rho; rw [Real.exp_le_one_iff]; linarith

theorem Dev.Harnack.rho_pos (s : ℝ) : 0 < rho s := Real.exp_pos _

theorem Dev.Harnack.meas_G {n : ℕ} (s : ℝ) (g : Space n → ℝ) (hg : Measurable g) (x : Space n) :
    Measurable (fun u : Fin n → ℝ => g (probe s x (WithLp.toLp 2 u))) := by
  refine hg.comp ?_
  unfold probe
  have : Measurable (fun u : Fin n → ℝ => (WithLp.toLp 2 u : Space n)) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable
  fun_prop

theorem Dev.Harnack.ouLin_eq {n : ℕ} (s : ℝ) (g : Space n → ℝ) (hg : Measurable g) (x : Space n) :
    ouLin s g x = ∫⁻ u, ENNReal.ofReal (g (probe s x (WithLp.toLp 2 u)))
      ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1) := by
  unfold ouLin
  rw [Dev.Harnack.gaussian_eq, lintegral_map]
  · have : Measurable (fun w : Space n => g (probe s x w)) := by
      refine hg.comp ?_
      unfold probe
      fun_prop
    exact ENNReal.measurable_ofReal.comp this
  · exact (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable

theorem chk_fact_5_8 (n : ℕ) (hn : 1 ≤ n) (s : ℝ) (hs : 0 < s) (g : Space n → ℝ)
    (hg0 : ∀ y, 0 ≤ g y) (hg : Measurable g) (x z : Space n) :
    ouLin s g z ≤
      ouLin s (fun y => g y ^ 2) x ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (Real.exp (‖z - x‖ ^ 2 / (2 * sigma s ^ 2))) := by
  open Dev.Harnack in
  set P := Measure.pi (fun _ : Fin n => gaussianReal 0 1) with hP
  have hσ := Dev.Harnack.sigma_pos hs
  set h : Fin n → ℝ := fun i => rho s * (z i - x i) / sigma s with hh
  have hG : Measurable (fun u : Fin n → ℝ => ENNReal.ofReal (g (probe s x (WithLp.toLp 2 u)))) :=
    ENNReal.measurable_ofReal.comp (Dev.Harnack.meas_G s g hg x)
  have hprobe : ∀ u : Fin n → ℝ, probe s z (WithLp.toLp 2 u) = probe s x (WithLp.toLp 2 (u + h)) := by
    intro u
    ext i
    simp only [probe, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hh, Pi.add_apply]
    field_simp
    ring
  have step1 : ouLin s g z = ∫⁻ u, Dev.Harnack.Psi h u *
      ENNReal.ofReal (g (probe s x (WithLp.toLp 2 u))) ∂P := by
    rw [Dev.Harnack.ouLin_eq s g hg z]
    simp_rw [hprobe]
    rw [← lintegral_map hG (measurable_add_const h), Dev.Harnack.map_shift_pi h,
      lintegral_withDensity_eq_lintegral_mul _ (Dev.Harnack.measurable_Psi h) hG]
    rfl
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq P (p := 2) (q := 2)
    (by constructor <;> norm_num [Real.HolderConjugate]) (Dev.Harnack.measurable_Psi h).aemeasurable
    hG.aemeasurable
  rw [step1]
  refine hCS.trans ?_
  have hsq : ∫⁻ u, ENNReal.ofReal (g (probe s x (WithLp.toLp 2 u))) ^ (2:ℝ) ∂P =
      ouLin s (fun y => g y ^ 2) x := by
    rw [Dev.Harnack.ouLin_eq s _ (hg.pow_const 2)]
    refine lintegral_congr fun u => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (hg0 _) (by norm_num)]
    simp
  rw [hsq, Dev.Harnack.lintegral_Psi_sq, mul_comm]
  gcongr
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num), ← Real.exp_mul]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.2
  have hn2 : ‖z - x‖ ^ 2 = ∑ i, (z i - x i) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]
    simp
  have hS : ∑ i, h i ^ 2 = rho s ^ 2 / sigma s ^ 2 * ‖z - x‖ ^ 2 := by
    rw [hn2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hh]; field_simp
  rw [hS]
  have hr := Dev.Harnack.rho_le hs
  have hr0 := (Dev.Harnack.rho_pos s).le
  have hr2 : rho s ^ 2 ≤ 1 := by nlinarith
  have : rho s ^ 2 / sigma s ^ 2 ≤ 1 / sigma s ^ 2 :=
    div_le_div_of_nonneg_right hr2 (by positivity)
  have hnn : 0 ≤ ‖z - x‖ ^ 2 := by positivity
  calc rho s ^ 2 / sigma s ^ 2 * ‖z - x‖ ^ 2 * (1 / 2)
      ≤ 1 / sigma s ^ 2 * ‖z - x‖ ^ 2 * (1 / 2) := by gcongr
    _ = ‖z - x‖ ^ 2 / (2 * sigma s ^ 2) := by field_simp

end GeoRobustLearn
end

theorem solution : type_of% @GeoRobustLearn.chk_fact_5_8 := @GeoRobustLearn.chk_fact_5_8
