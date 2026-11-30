-- Prove2me | solution 1 for PeskirShiryaev.SharpInequalities.sharp_plain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:17:00.614071+00:00
-- url     : https://prove2.me/submissions/9a86b5a8-890a-431d-b525-6c9d022cb8ef

import Theorems.hex_da.hex_9b.Thm_PeskirShiryaev_SharpInequalities_jump_example
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.MeasureTheory.Integral.ExpDecay
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace SPAux

noncomputable def dens (r : ℝ) : ℝ≥0 :=
  ((Ioi (0:ℝ)).indicator (fun r => Real.exp (-r)) r).toNNReal

lemma dens_meas : Measurable dens :=
  ((Real.measurable_exp.comp measurable_neg).indicator measurableSet_Ioi).real_toNNReal

lemma dens_pos {r : ℝ} (hr : 0 < r) : (dens r : ℝ) = Real.exp (-r) := by
  simp [dens, indicator_of_mem (show r ∈ Ioi (0:ℝ) from hr), (Real.exp_pos _).le]

lemma dens_nonpos {r : ℝ} (hr : r ≤ 0) : dens r = 0 := by
  simp [dens, indicator_of_notMem (show r ∉ Ioi (0:ℝ) from not_lt.2 hr)]

noncomputable def nu : Measure ℝ := volume.withDensity (fun r => (dens r : ℝ≥0∞))

lemma nu_Ioi {u : ℝ} (hu : 0 ≤ u) : nu (Ioi u) = ENNReal.ofReal (Real.exp (-u)) := by
  rw [nu, withDensity_apply _ measurableSet_Ioi]
  have : ∫⁻ r in Ioi u, (dens r : ℝ≥0∞) = ∫⁻ r in Ioi u, ENNReal.ofReal (Real.exp (-r)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
    rw [← dens_pos (lt_of_le_of_lt hu hr), ENNReal.ofReal_coe_nnreal]
  rw [this, ← ofReal_integral_eq_lintegral_ofReal, integral_exp_neg_Ioi]
  · have := exp_neg_integrableOn_Ioi u (b := 1) one_pos
    simp only [neg_mul, one_mul] at this
    exact this
  · exact Filter.Eventually.of_forall (fun r => (Real.exp_pos _).le)

lemma nu_Iic : nu (Iic 0) = 0 := by
  rw [nu, withDensity_apply _ measurableSet_Iic]
  have : ∫⁻ r in Iic (0:ℝ), (dens r : ℝ≥0∞) = ∫⁻ r in Iic (0:ℝ), 0 := by
    refine setLIntegral_congr_fun measurableSet_Iic (fun r hr => ?_)
    simp [dens_nonpos hr]
  rw [this]; simp

lemma nu_real_Ioi {u : ℝ} (hu : 0 ≤ u) : nu.real (Ioi u) = Real.exp (-u) := by
  rw [measureReal_def, nu_Ioi hu, ENNReal.toReal_ofReal (Real.exp_pos _).le]

instance nu_prob : IsProbabilityMeasure nu := by
  constructor
  rw [← Iic_union_Ioi (a := (0:ℝ)), measure_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
    nu_Iic, nu_Ioi le_rfl]
  simp

lemma integral_nu (g : ℝ → ℝ) : ∫ r, g r ∂nu = ∫ r in Ioi 0, Real.exp (-r) * g r := by
  rw [nu, integral_withDensity_eq_integral_smul dens_meas, ← integral_indicator measurableSet_Ioi]
  congr 1; funext r
  by_cases hr : 0 < r
  · rw [indicator_of_mem (show r ∈ Ioi (0:ℝ) from hr), NNReal.smul_def, dens_pos hr, smul_eq_mul]
  · rw [indicator_of_notMem (show r ∉ Ioi (0:ℝ) from hr), dens_nonpos (not_lt.1 hr)]; simp

lemma setIntegral_nu (g : ℝ → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    ∫ r in Ioi u, g r ∂nu = ∫ r in Ioi u, Real.exp (-r) * g r := by
  rw [nu, setIntegral_withDensity_eq_setIntegral_smul dens_meas _ measurableSet_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
  simp only [NNReal.smul_def, smul_eq_mul, dens_pos (lt_of_le_of_lt hu hr)]

lemma integrable_nu {g : ℝ → ℝ} (hg : IntegrableOn (fun r => Real.exp (-r) * g r) (Ioi 0)) :
    Integrable g nu := by
  rw [nu, integrable_withDensity_iff_integrable_smul dens_meas]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
  constructor
  · exact (integrableOn_zero).congr_fun (fun r hr => by simp [dens_nonpos (show r ≤ 0 from hr)])
      measurableSet_Iic
  · exact hg.congr_fun (fun r hr => by simp [NNReal.smul_def, dens_pos (show 0 < r from hr)])
      measurableSet_Ioi

lemma ae_nu_pos : ∀ᵐ r ∂nu, 0 < r := by
  rw [ae_iff]
  refine measure_mono_null (fun r hr => ?_) nu_Iic
  simpa using hr

lemma int_exp {β : ℝ} (hβ : 0 < β) (u : ℝ) :
    ∫ r in Ioi u, Real.exp (-β * r) = Real.exp (-β * u) / β := by
  rw [integral_exp_mul_Ioi (by linarith) u]
  field_simp

lemma intOn_exp {β : ℝ} (hβ : 0 < β) (u : ℝ) :
    IntegrableOn (fun r => Real.exp (-β * r)) (Ioi u) :=
  exp_neg_integrableOn_Ioi u hβ

lemma int_mul_exp {β : ℝ} (hβ : 0 < β) :
    ∫ r in Ioi 0, r * Real.exp (-β * r) = 1 / β ^ 2 := by
  have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := β) two_pos hβ
  norm_num at this
  rw [show (fun r : ℝ => r * Real.exp (-β * r)) = fun r => r * Real.exp (-(β * r)) by
    funext r; ring_nf, this]
  rw [one_div]

lemma intOn_mul_exp {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun r => r * Real.exp (-β * r)) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [int_mul_exp hβ]; positivity

end SPAux

open PeskirShiryaev.SharpInequalities SPAux in
theorem solution (x c : ℝ) (hx : 0 ≤ x) (hc : 1 < c) : SharpAt LogCost.plain x c := by
  have hc0 : 0 < c := by linarith
  have hc1 : 0 < c - 1 := by linarith
  have hv : 0 < vStar c := by unfold vStar; positivity
  set a := max x (vStar c) with ha_def
  have ha : 0 < a := lt_of_lt_of_le hv (le_max_right _ _)
  set β := (c - 1) / c with hβ_def
  have hβ : 0 < β := div_pos hc1 hc0
  have hβv : β * vStar c = Real.exp (-1) := by
    rw [hβ_def, vStar, Real.exp_neg]; field_simp
  have hβa : Real.exp (-1) ≤ β * a := by
    rw [← hβv]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) hβ.le
  have key : ∀ r, Real.exp (-r) * Real.exp (r / c) = Real.exp (-β * r) := by
    intro r; rw [← Real.exp_add]; congr 1; rw [hβ_def]; field_simp; ring
  let φ : ℝ → ℝ := fun r => a * Real.exp (r / c)
  let ψ : ℝ → ℝ := fun r => β * a * Real.exp (r / c)
  have hφe : (fun r => Real.exp (-r) * φ r) = fun r => a * Real.exp (-β * r) := by
    funext r; simp only [φ]; rw [← key r]; ring
  have hψe : (fun r => Real.exp (-r) * ψ r) = fun r => β * a * Real.exp (-β * r) := by
    funext r; simp only [ψ]; rw [← key r]; ring
  have hGe : (fun r => Real.exp (-r) * (ψ r * Real.log (ψ r))) =
      fun r => β * a * Real.log (β * a) * Real.exp (-β * r) +
        β * a / c * (r * Real.exp (-β * r)) := by
    funext r
    have hpos : 0 < β * a := mul_pos hβ ha
    simp only [ψ]
    rw [Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp, ← key r]; ring
  have hφi : Integrable φ nu := by
    apply integrable_nu; rw [hφe]; exact (intOn_exp hβ 0).const_mul a
  have hφint : ∫ r, φ r ∂nu = a / β := by
    rw [integral_nu, show (fun r => Real.exp (-r) * φ r) = fun r => a * Real.exp (-β * r) from hφe,
      integral_const_mul, int_exp hβ]; simp; ring
  have hmart : ∀ u, 0 ≤ u → ∫ r in Ioi u, ψ r ∂nu = φ u * nu.real (Ioi u) := by
    intro u hu
    rw [setIntegral_nu _ hu,
      show (fun r => Real.exp (-r) * ψ r) = fun r => β * a * Real.exp (-β * r) from hψe,
      integral_const_mul, int_exp hβ, nu_real_Ioi hu]
    simp only [φ]
    rw [show a * Real.exp (u / c) * Real.exp (-u) = a * (Real.exp (-u) * Real.exp (u / c)) by ring,
      key u]
    field_simp
  obtain ⟨Q, 𝒢, Z, L, hQ, hZ, hL, htend, hcost, hfull⟩ :=
    jump_example x hx nu nu_Iic φ ψ (by fun_prop)
      (fun r s hrs => by
        simp only [φ]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hrs hc0.le))
          ha.le)
      (by simp [φ]; exact le_max_left _ _) (by fun_prop)
      (fun r => by simp only [ψ]; positivity)
      (fun r _ => by
        simp only [ψ, φ]
        have : β ≤ 1 := by rw [hβ_def, div_le_one hc0]; linarith
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this ha.le)
          (Real.exp_pos (r / c)).le
        linarith)
      hφi hmart

  set V : ℝ := a * Real.log (β * a) + a / (c - 1) with hV
  have hGi : IntegrableOn (fun r => Real.exp (-r) * (ψ r * Real.log (ψ r))) (Ioi 0) := by
    rw [hGe]
    exact ((intOn_exp hβ 0).const_mul _).add ((intOn_mul_exp hβ).const_mul _)
  have hGint : ∫ r, ψ r * Real.log (ψ r) ∂nu = V := by
    rw [integral_nu, hGe, integral_add ((intOn_exp hβ 0).const_mul _)
      ((intOn_mul_exp hβ).const_mul _), integral_const_mul, integral_const_mul, int_exp hβ,
      int_mul_exp hβ]
    simp only [mul_zero, Real.exp_zero, hV, hβ_def]
    field_simp
  have hFi : Integrable (fun r => ψ r * Real.log (ψ r) + 1 / Real.exp 1) nu :=
    (integrable_nu hGi).add (integrable_const _)
  have hFnn : 0 ≤ᵐ[nu] fun r => ψ r * Real.log (ψ r) + 1 / Real.exp 1 := by
    filter_upwards [ae_nu_pos] with r hr
    have h1 : Real.exp (-1) ≤ ψ r := by
      simp only [ψ]
      calc Real.exp (-1) ≤ β * a := hβa
        _ ≤ β * a * Real.exp (r / c) := by
          have : 1 ≤ Real.exp (r / c) := Real.one_le_exp (div_nonneg hr.le hc0.le)
          nlinarith [mul_pos hβ ha]
    have h2 := Real.mul_log_strictMonoOn.monotoneOn (Set.mem_Ici.2 le_rfl) (show ψ r ∈ Ici (Real.exp (-1)) from h1) h1
    simp only [Real.log_exp] at h2
    have : 1 / Real.exp 1 = Real.exp (-1) := by rw [Real.exp_neg, one_div]
    show 0 ≤ ψ r * Real.log (ψ r) + 1 / Real.exp 1
    linarith
  have hcostν : costExpectation nu LogCost.plain ψ = ((V : ℝ) : EReal) := by
    unfold costExpectation logarithmicCost
    rw [← ofReal_integral_eq_lintegral_ofReal hFi hFnn, EReal.coe_ennreal_ofReal,
      integral_add (integrable_nu hGi) (integrable_const _), hGint]
    have h0 : 0 ≤ V + ∫ r, (1 / Real.exp 1) ∂nu := by
      rw [← hGint, ← integral_add (integrable_nu hGi) (integrable_const _)]
      exact integral_nonneg_of_ae hFnn
    rw [max_eq_left h0, integral_const]
    simp only [probReal_univ, one_smul]
    rw [← EReal.coe_sub]; congr 1; ring
  refine ⟨Q, 𝒢, Z, L, hQ, hZ, hL, htend, ?_, ?_⟩
  · rw [hcost, hcostν]; exact EReal.coe_lt_top _
  · rw [hcost, hcostν, hfull, hφint, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    have hB : boundConstant LogCost.plain x c = -c * a * Real.log (β * a) := by
      simp only [boundConstant]
      split_ifs with hxv
      · have : a = vStar c := max_eq_right hxv
        rw [this, hβv, Real.log_exp, vStar]; field_simp
      · have : a = x := max_eq_left (le_of_not_ge hxv)
        have hx0 : 0 < x := by rw [← this]; exact ha
        rw [this, show c / (x * (c - 1)) = (β * x)⁻¹ by rw [hβ_def]; field_simp, Real.log_inv]
        ring
    rw [hB, hV, hβ_def]
    field_simp
    ring
