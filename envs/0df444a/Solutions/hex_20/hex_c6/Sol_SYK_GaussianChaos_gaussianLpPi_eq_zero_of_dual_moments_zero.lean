-- Prove2me | solution 1 for SYK.GaussianChaos.gaussianLpPi_eq_zero_of_dual_moments_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:11:40.205148+00:00
-- url     : https://prove2.me/submissions/22bb91a0-d04f-455a-b9ef-6736bdaa64c6

module
public import Definitions.hex_ef.hex_34.Def_SYK_Probability_GaussianChaos_HermiteDensity
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_b3.hex_2f.Def_SYK_Probability_GaussianMomentDetermination
public import Definitions.hex_1e.hex_cf.Def_SYK_Probability_GaussianChaos_PolynomialDensity
public import Theorems.hex_07.hex_0c.Thm_SYK_GaussianChaos_gaussianExpDual_memLp_two
public import Theorems.hex_2e.hex_d3.Thm_SYK_Probability_measure_eq_of_moments

section
public section
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
open SYK.Probability
namespace SYK.GaussianChaos
private theorem gaussianPositiveMeasurePi_finite {ι : Type*} [Fintype ι]
    (f : Lp ℝ 2 (gaussianCouplings ι)) :
    IsFiniteMeasure (gaussianPositiveMeasurePi f) := by
  apply isFiniteMeasure_withDensity_ofReal
  exact ((Lp.memLp f).integrable (by norm_num)).2
private theorem gaussianPositiveMeasurePi_integrable_exp_dual {ι : Type*} [Fintype ι]
    (f : Lp ℝ 2 (gaussianCouplings ι))
    (L : StrongDual ℝ (ι → ℝ)) (t : ℝ) :
    Integrable (fun g => Real.exp (t * L g)) (gaussianPositiveMeasurePi f) := by
  have hmeas : AEMeasurable (fun g : ι → ℝ => ENNReal.ofReal (f g))
      (gaussianCouplings ι) := (Lp.memLp f).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [gaussianPositiveMeasurePi,
    integrable_withDensity_iff_integrable_smul₀' hmeas (by simp)]
  have hpos := ((Lp.memLp f).integrable_mul (gaussianExpDual_memLp_two L t)).pos_part
  convert hpos using 1
  funext g
  rw [smul_eq_mul, ENNReal.toReal_ofReal',
    max_mul_of_nonneg (f g) 0 (le_of_lt (Real.exp_pos _))]
  simp
private theorem integral_gaussianPositiveMeasurePi {ι : Type*} [Fintype ι]
    (f : Lp ℝ 2 (gaussianCouplings ι)) (h : (ι → ℝ) → ℝ) :
    (∫ g, h g ∂gaussianPositiveMeasurePi f) =
      ∫ g, max (f g) 0 * h g ∂gaussianCouplings ι := by
  have hmeas : AEMeasurable (fun g : ι → ℝ => ENNReal.ofReal (f g))
      (gaussianCouplings ι) := (Lp.memLp f).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [gaussianPositiveMeasurePi,
    integral_withDensity_eq_integral_toReal_smul₀ hmeas (by simp)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal']
private theorem gaussianPositiveMeasurePi_integrable_pow_dual {ι : Type*} [Fintype ι]
    (f : Lp ℝ 2 (gaussianCouplings ι))
    (L : StrongDual ℝ (ι → ℝ)) (n : ℕ) :
    Integrable (fun g => (L g) ^ n) (gaussianPositiveMeasurePi f) := by
  have hset : integrableExpSet L (gaussianPositiveMeasurePi f) = Set.univ := by
    ext t
    simp [integrableExpSet, gaussianPositiveMeasurePi_integrable_exp_dual f L t]
  simpa using (integrable_pow_of_mem_interior_integrableExpSet
    (X := L) (μ := gaussianPositiveMeasurePi f) (by simp [hset]) n)
private theorem gaussianPositivePartPi_mul_pow_integrable {ι : Type*} [Fintype ι]
    (f : Lp ℝ 2 (gaussianCouplings ι))
    (L : StrongDual ℝ (ι → ℝ)) (n : ℕ) :
    Integrable (fun g => max (f g) 0 * (L g) ^ n) (gaussianCouplings ι) := by
  have hmeas : AEMeasurable (fun g : ι → ℝ => ENNReal.ofReal (f g))
      (gaussianCouplings ι) := (Lp.memLp f).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have h := (integrable_withDensity_iff_integrable_smul₀'
    hmeas (by simp)).mp (gaussianPositiveMeasurePi_integrable_pow_dual f L n)
  simpa only [gaussianPositiveMeasurePi, smul_eq_mul, ENNReal.toReal_ofReal'] using h
private theorem gaussianPositiveMeasurePi_moments_eq_of_orthogonal {ι : Type*} [Fintype ι]
    (f : Lp ℝ 2 (gaussianCouplings ι))
    (L : StrongDual ℝ (ι → ℝ))
    (horth : ∀ n : ℕ, ∫ g, f g * (L g) ^ n ∂gaussianCouplings ι = 0)
    (n : ℕ) :
    (∫ g, (L g) ^ n ∂gaussianPositiveMeasurePi f) =
      ∫ g, (L g) ^ n ∂gaussianPositiveMeasurePi (-f) := by
  rw [integral_gaussianPositiveMeasurePi, integral_gaussianPositiveMeasurePi]
  have hpoint : (fun g : ι → ℝ => max ((-f) g) 0 * (L g) ^ n) =ᵐ[gaussianCouplings ι]
      (fun g => max (-(f g)) 0 * (L g) ^ n) := by
    filter_upwards [Lp.coeFn_neg f] with g hg
    simp only [Pi.neg_apply] at hg
    rw [hg]
  have hneg : (∫ g, max ((-f) g) 0 * (L g) ^ n ∂gaussianCouplings ι) =
      ∫ g, max (-(f g)) 0 * (L g) ^ n ∂gaussianCouplings ι := by
    exact integral_congr_ae hpoint
  rw [hneg]
  have hdecomp : (fun g : ι → ℝ => max (f g) 0 * (L g) ^ n -
      max (-(f g)) 0 * (L g) ^ n) = (fun g => f g * (L g) ^ n) := by
    funext g
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  have hnegInt : Integrable (fun g : ι → ℝ => max (-(f g)) 0 * (L g) ^ n)
      (gaussianCouplings ι) :=
    (gaussianPositivePartPi_mul_pow_integrable (-f) L n).congr hpoint
  have h := integral_sub (gaussianPositivePartPi_mul_pow_integrable f L n) hnegInt
  rw [hdecomp, horth n] at h
  linarith
private theorem gaussianPositiveMeasurePi_map_eq_neg_of_orthogonal {ι : Type*} [Fintype ι]
    (f : Lp ℝ 2 (gaussianCouplings ι))
    (L : StrongDual ℝ (ι → ℝ))
    (horth : ∀ n : ℕ, ∫ g, f g * (L g) ^ n ∂gaussianCouplings ι = 0) :
    (gaussianPositiveMeasurePi f).map L = (gaussianPositiveMeasurePi (-f)).map L := by
  letI := gaussianPositiveMeasurePi_finite f
  letI := gaussianPositiveMeasurePi_finite (-f)
  apply measure_eq_of_moments
  · intro t
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    exact gaussianPositiveMeasurePi_integrable_exp_dual f L t
  · intro t
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    exact gaussianPositiveMeasurePi_integrable_exp_dual (-f) L t
  · intro n
    rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
    exact gaussianPositiveMeasurePi_moments_eq_of_orthogonal f L horth n
private theorem gaussianPositiveMeasurePi_eq_neg_of_dual_moments {ι : Type*} [Fintype ι]
    (f : Lp ℝ 2 (gaussianCouplings ι))
    (horth : ∀ (L : StrongDual ℝ (ι → ℝ)) (n : ℕ),
      ∫ g, f g * (L g) ^ n ∂gaussianCouplings ι = 0) :
    gaussianPositiveMeasurePi f = gaussianPositiveMeasurePi (-f) := by
  letI := gaussianPositiveMeasurePi_finite f
  letI := gaussianPositiveMeasurePi_finite (-f)
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
  rw [gaussianPositiveMeasurePi_map_eq_neg_of_orthogonal f L (horth L)]
end SYK.GaussianChaos
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
open SYK.Probability
open SYK SYK.GaussianChaos
namespace SYK.GaussianChaos
theorem _root_.solution {ι : Type*} [Fintype ι]
    (f : Lp ℝ 2 (gaussianCouplings ι))
    (horth : ∀ (L : StrongDual ℝ (ι → ℝ)) (n : ℕ),
      ∫ g, f g * (L g) ^ n ∂gaussianCouplings ι = 0) :
    f = 0 := by
  have hmeasure := gaussianPositiveMeasurePi_eq_neg_of_dual_moments f horth
  have hmeas : AEMeasurable (fun g : ι → ℝ => ENNReal.ofReal (f g))
      (gaussianCouplings ι) := (Lp.memLp f).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hmeasNeg : AEMeasurable (fun g : ι → ℝ => ENNReal.ofReal ((-f) g))
      (gaussianCouplings ι) := (Lp.memLp (-f)).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hpos := Measure.rnDeriv_withDensity₀ (gaussianCouplings ι) hmeas
  have hneg := Measure.rnDeriv_withDensity₀ (gaussianCouplings ι) hmeasNeg
  change (gaussianPositiveMeasurePi f).rnDeriv (gaussianCouplings ι) =ᵐ[
    gaussianCouplings ι]
    (fun g => ENNReal.ofReal (f g)) at hpos
  change (gaussianPositiveMeasurePi (-f)).rnDeriv (gaussianCouplings ι) =ᵐ[
    gaussianCouplings ι]
    (fun g => ENNReal.ofReal ((-f) g)) at hneg
  rw [hmeasure] at hpos
  have heq := hpos.symm.trans hneg
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [heq, Lp.coeFn_neg f] with g hg hgneg
  simp only [Pi.neg_apply] at hgneg
  rw [hgneg] at hg
  have hgreal := congrArg ENNReal.toReal hg
  simp only [ENNReal.toReal_ofReal'] at hgreal
  have h := max_zero_sub_max_neg_zero_eq_self (f g)
  rw [hgreal, sub_self] at h
  exact h.symm
end SYK.GaussianChaos
