-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.size_biased_cbi_laplace_positive_start
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T22:20:18.677113+00:00
-- url     : https://prove2.me/submissions/59b726af-6812-4e4c-b9a6-8f176d1c6ac1

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_8e.hex_83.Thm_Kyprianou_Ch10_Grey_actual_population_first_moment
import Theorems.hex_5f.hex_5e.Thm_Kyprianou_Ch10_Grey_supercritical_iff_negative_mechanism_value
import Theorems.hex_a6.hex_b2.Thm_Kyprianou_Ch10_Grey_finite_slope_iff_large_jump_first_moment
import Theorems.hex_de.hex_dc.Thm_Kyprianou_Ch10_Grey_actual_cumulant_derivative_from_size_bias
import Theorems.hex_0a.hex_b2.Thm_Kyprianou_Ch10_Grey_positive_cumulant_at_finite_time
import Theorems.hex_ad.hex_d5.Thm_Kyprianou_Ch10_Grey_positive_branching_derivative_continuous
import Theorems.hex_d7.hex_1a.Thm_Kyprianou_Ch10_Grey_branching_derivative_above_origin_slope
import Theorems.hex_10.hex_14.Thm_Kyprianou_Ch10_Grey_tilted_population_laplace_integral
import Theorems.hex_28.hex_42.Thm_Kyprianou_Ch10_Grey_tilted_population_immigration_laplace_positive
import Theorems.hex_b0.hex_0f.Thm_Kyprianou_Ch10_Grey_immigration_flow_integral
import Theorems.hex_21.hex_f1.Thm_Kyprianou_Ch10_Grey_non_supercritical_mechanism_zero_or_grows
import Theorems.hex_84.hex_61.Thm_Kyprianou_Ch10_Grey_positive_root_iff_supercritical
import Theorems.hex_6c.hex_87.Thm_Kyprianou_Ch10_Grey_largest_mechanism_root_exists_and_tail_positive
import Theorems.hex_ae.hex_80.Thm_Kyprianou_Ch10_Grey_size_biased_immigration_equals_derivative_gap
import Theorems.hex_77.hex_5a.Thm_Kyprianou_Ch10_Grey_cumulant_exponential_squeeze

set_option autoImplicit false
set_option maxHeartbeats 900000
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey
open Kyprianou.Ch10.StageDConditioning (populationDensity sizeBiasedImmigration)

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (u : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T)
    (hL : ∀ x t θ : Time, laplace Y x t θ = expNegMass (Real.toNNReal (u (t : ℝ) θ)) (x : Mass))
    (hk : T.killing = 0) (ρ : ℝ) (hρ : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (hn : 0 ≤ ρ)
    (I : Immigration.Parameters) (hI : ∀ θ : Time, Immigration.phi I θ = sizeBiasedImmigration T θ)
    (x t θ : Time) (hx : 0 < x) :
    (∫⁻ w, expNegMass θ (Y.process t w) ∂ (Y.law x).withDensity (populationDensity Y ρ x t)) =
      expNegMass (Real.toNNReal (u (t : ℝ) θ)) (x : Mass) *
      Immigration.expNegExtended (∫⁻ s in Icc (0 : ℝ) (t : ℝ),
        Immigration.phi I (Real.toNNReal (u ((t-Real.toNNReal s : Time) : ℝ) θ)) ∂volume) := by
  have hxR : 0 < (x : ℝ) := by exact_mod_cast hx
  have hp0 : Immigration.phi I 0 = 0 := by simp [Immigration.phi,Immigration.kernel]
  have h0 : Mechanism.psi T 0 = 0 := by simp [Mechanism.psi,Mechanism.jumpIntegrand,hk]
  have hnot : ¬ SupercriticalMechanism (Mechanism.psi T) := by
    rintro ⟨r,hr,hn'⟩
    rw [tendsto_nhds_unique hr hρ] at hn'
    exact hn'.not_ge (EReal.coe_nonneg.mpr hn)
  have hψ : ∀ q : Time, 0 ≤ Mechanism.psi T q := by
    intro q
    by_contra! H
    have hq : 0 < q := by by_contra! h; rw [le_antisymm h zero_le,h0] at H; exact lt_irrefl _ H
    exact hnot ((supercritical_iff_negative_mechanism_value T hk).mpr ⟨q,hq,H⟩)
  have hMoment := actual_population_first_moment Y T ⟨u,hu,hL⟩ hk ρ hρ hn x t hx
  have hPhi (q : Time) (hq : 0 < q) :
      Immigration.phi I q = ENNReal.ofReal
        (deriv (fun r : ℝ => Mechanism.psi T r.toNNReal) (q : ℝ)-ρ) := by
    rw [hI,size_biased_immigration_equals_derivative_gap T ρ hρ q hq]
  by_cases hz : θ = 0
  · subst θ
    have hZero (s : ℝ) (hs : 0 ≤ s) : u s 0 = 0 := by
      have H := cumulant_exponential_squeeze T u hu hψ 0 0 0 (by
        intro v h₁ h₂
        have h : v = 0 := le_antisymm (by simpa using h₂) h₁
        simp [h,h0]) s hs
      exact le_antisymm (by simpa using H.2) (by simpa using H.1)
    rw [tilted_population_laplace_integral Y ρ x t 0 hx hMoment.1]
    simp only [NNReal.coe_zero,neg_zero,zero_mul,Real.exp_zero,mul_one]
    rw [hMoment.2,hZero _ t.coe_nonneg,Real.toNNReal_zero]
    have hs : (fun s : ℝ => Immigration.phi I (Real.toNNReal (u ((t-Real.toNNReal s : Time) : ℝ) 0))) =
        fun _ => (0 : Mass) := by funext s; rw [hZero _ ((t-Real.toNNReal s).coe_nonneg),Real.toNNReal_zero,hp0]
    rw [hs,lintegral_zero]
    have hf : Real.exp (ρ*(t : ℝ)) / (x : ℝ) * ((x : ℝ)*Real.exp (-ρ*(t : ℝ))) = 1 := by
      rw [← mul_assoc,div_mul_cancel₀ _ hxR.ne',← Real.exp_add]
      simp
    rw [hf]
    simp [Immigration.expNegExtended,expNegMass]
  have hθ : 0 < θ := pos_iff_ne_zero.mpr hz
  rcases non_supercritical_mechanism_zero_or_grows T hk hnot with hzero | hGrow
  · have hρ₀ : ρ = 0 := by
      have H : HasRightSlope (Mechanism.psi T) (0 : EReal) := by simp [HasRightSlope,hzero]
      exact_mod_cast tendsto_nhds_unique hρ H
    have hU (s : ℝ) (hs : 0 ≤ s) (q : Time) : u s q = (q : ℝ) := by
      have H := cumulant_exponential_squeeze T u hu hψ q 0 0 (by simp [hzero]) s hs
      exact le_antisymm (by simpa using H.2) (by simpa using H.1)
    have hI0 (q : Time) : Immigration.phi I q = 0 := by
      by_cases hq : q = 0
      · simpa only [hq] using hp0
      · rw [hPhi q (pos_iff_ne_zero.mpr hq),hρ₀]
        simp [hzero]
    have hDer : HasDerivAt (fun r : ℝ => u (t : ℝ) r.toNNReal) 1 (θ : ℝ) := by
      refine (hasDerivAt_id _).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < (θ : ℝ) by exact_mod_cast hθ)] with r hr
      rw [hU _ t.coe_nonneg,Real.coe_toNNReal _ (le_of_lt hr)]
      rfl
    let A := ∫ w, (Y.process t w).toReal * Real.exp (-(θ : ℝ) * (Y.process t w).toReal) ∂Y.law x
    have H := actual_cumulant_derivative_from_size_bias Y T u hu hL hk ρ hρ hn x t θ hx hθ
    have H' : A / ((x : ℝ)*Real.exp (-(u (t : ℝ) θ * (x : ℝ)))) = 1 := H.unique hDer
    have hA := (div_eq_iff (mul_ne_zero hxR.ne' (Real.exp_pos _).ne')).mp H'
    rw [tilted_population_laplace_integral Y ρ x t θ hx hMoment.1]
    change ENNReal.ofReal (Real.exp (ρ*(t : ℝ)) / (x : ℝ) * A) = _
    simp only [hA,hI0,lintegral_zero,hρ₀,zero_mul,Real.exp_zero,one_mul]
    rw [← mul_assoc,div_mul_cancel₀ _ hxR.ne']
    simp [Immigration.expNegExtended,expNegMass,Real.coe_toNNReal _ (hu.2 _ t.coe_nonneg θ).1]
  · obtain ⟨r,hr,hroot,hpos⟩ := largest_mechanism_root_exists_and_tail_positive T hk hGrow
    have hr0 : r = 0 := by
      apply le_antisymm _ zero_le
      by_contra! H
      exact hnot ((positive_root_iff_supercritical T hk hGrow).mp (by rw [hroot]; exact ENNReal.coe_pos.mpr H))
    have hψp (q : Time) (hq : 0 < q) : 0 < Mechanism.psi T q := hpos q (hr0.symm ▸ hq)
    have hM := (finite_slope_iff_large_jump_first_moment T).mp ⟨ρ,hρ⟩
    have hUp (s : ℝ) (hs : 0 ≤ s) : 0 < u s θ := positive_cumulant_at_finite_time T u hu h0 hψ s hs θ hθ
    let D := deriv (fun r : ℝ => Mechanism.psi T r.toNNReal)
    obtain ⟨hJ,hJp⟩ := immigration_flow_integral T u hu I ρ D
      (positive_branching_derivative_continuous T hM)
      (branching_derivative_above_origin_slope T hk hM ρ hρ) hPhi t θ hUp
    rw [tilted_population_immigration_laplace_positive Y T u hu hL hk ρ hρ hn hψp x t θ hx hθ,
      hJ]
    simp only [expNegMass,ENNReal.coe_ne_top,if_false,ENNReal.coe_toReal,
      Real.coe_toNNReal _ (hu.2 _ t.coe_nonneg θ).1,
      Immigration.expNegExtended,ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hJp]
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
