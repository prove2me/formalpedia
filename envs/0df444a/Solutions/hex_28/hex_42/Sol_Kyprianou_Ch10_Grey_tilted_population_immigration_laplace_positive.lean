-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.tilted_population_immigration_laplace_positive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T20:48:46.713343+00:00
-- url     : https://prove2.me/submissions/1372980b-3435-4326-8a60-d1e269ca10cb

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_8e.hex_83.Thm_Kyprianou_Ch10_Grey_actual_population_first_moment
import Theorems.hex_a6.hex_b2.Thm_Kyprianou_Ch10_Grey_finite_slope_iff_large_jump_first_moment
import Theorems.hex_de.hex_dc.Thm_Kyprianou_Ch10_Grey_actual_cumulant_derivative_from_size_bias
import Theorems.hex_4f.hex_8f.Thm_Kyprianou_Ch10_Grey_positive_cumulant_derivative_ratio
import Theorems.hex_ab.hex_fc.Thm_Kyprianou_Ch10_Grey_positive_cumulant_ratio_exponential
import Theorems.hex_0a.hex_b2.Thm_Kyprianou_Ch10_Grey_positive_cumulant_at_finite_time
import Theorems.hex_ad.hex_d5.Thm_Kyprianou_Ch10_Grey_positive_branching_derivative_continuous
import Theorems.hex_10.hex_14.Thm_Kyprianou_Ch10_Grey_tilted_population_laplace_integral
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch10_Grey_branching_derivative_at_positive_parameter
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey
open Kyprianou.Ch10.StageDConditioning (populationDensity)

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (u : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T)
    (hL : ∀ x t θ : Time, laplace Y x t θ = expNegMass (Real.toNNReal (u (t : ℝ) θ)) (x : Mass))
    (hk : T.killing = 0) (ρ : ℝ) (hρ : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (hn : 0 ≤ ρ)
    (hψp : ∀ r : Time, 0 < r → 0 < Mechanism.psi T r)
    (x t θ : Time) (hx : 0 < x) (hθ : 0 < θ) :
    let ψ := fun r : ℝ => Mechanism.psi T r.toNNReal
    (∫⁻ w, expNegMass θ (Y.process t w) ∂ (Y.law x).withDensity (populationDensity Y ρ x t)) =
      ENNReal.ofReal (Real.exp (-(u (t : ℝ) θ * (x : ℝ))) *
        Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), (deriv ψ) (u s θ) - ρ))) := by
  let ψ := fun r : ℝ => Mechanism.psi T r.toNNReal
  let D := deriv ψ
  let v := fun s : ℝ => u s θ
  let A := ∫ w, (Y.process t w).toReal * Real.exp (-(θ : ℝ) * (Y.process t w).toReal) ∂Y.law x
  let L := Real.exp (-(u (t : ℝ) θ * (x : ℝ)))
  let J := ∫ s in (0 : ℝ)..(t : ℝ), D (v s)
  have hxR : 0 < (x : ℝ) := by exact_mod_cast hx
  have hθR : 0 < (θ : ℝ) := by exact_mod_cast hθ
  have h0 : Mechanism.psi T 0 = 0 := by simp [Mechanism.psi,Mechanism.jumpIntegrand,hk]
  have hψ (r : Time) : 0 ≤ Mechanism.psi T r := by
    by_cases hr : r = 0
    · simp [hr,h0]
    · exact (hψp r (pos_iff_ne_zero.mpr hr)).le
  have hpos (s : ℝ) (hs : 0 ≤ s) (q : Time) (hq : 0 < q) : 0 < u s q :=
    positive_cumulant_at_finite_time T u hu h0 hψ s hs q hq
  have hPc : ContinuousOn ψ (Ioi 0) :=
    ((branching_psi_continuous_convex T).2.1.comp continuous_real_toNNReal).continuousOn
  have hp (r : ℝ) (hr : 0 < r) : 0 < ψ r := hψp _ (Real.toNNReal_pos.mpr hr)
  have hM := (finite_slope_iff_large_jump_first_moment T).mp ⟨ρ,hρ⟩
  have hDc : ContinuousOn D (Ioi 0) := positive_branching_derivative_continuous T hM
  have hD (r : ℝ) (hr : 0 < r) : HasDerivAt ψ (D r) r := by
    have hrp : 0 < r.toNNReal := Real.toNNReal_pos.mpr hr
    have h := (branching_derivative_at_positive_parameter T hM r.toNNReal hrp).2
    have h' : DifferentiableAt ℝ ψ r := by
      simpa only [ψ,Real.coe_toNNReal _ hr.le] using h.differentiableAt
    exact h'.hasDerivAt
  have hDv : HasDerivAt (fun q : ℝ => u (t : ℝ) q.toNNReal)
      (A / ((x : ℝ) * L)) (θ : ℝ) :=
    actual_cumulant_derivative_from_size_bias Y T u hu hL hk ρ hρ hn x t θ hx hθ
  have hR : A / ((x : ℝ)*L) = ψ (v (t : ℝ)) / ψ (θ : ℝ) := by
    simpa only [ψ,v,Real.toNNReal_coe] using
      positive_cumulant_derivative_ratio T u hu hPc hp hpos (t : ℝ) t.coe_nonneg _ _ hθR hDv
  have hR' : ψ (v (t : ℝ)) / ψ (θ : ℝ) = Real.exp (-J) := by
    simpa only [ψ,Real.toNNReal_coe,J,v] using
      positive_cumulant_ratio_exponential T u hu D hDc hD hp θ hθ (t : ℝ) t.coe_nonneg
        (fun s hs => hpos s hs θ hθ)
  have he : A = Real.exp (-J) * ((x : ℝ)*L) :=
    (div_eq_iff (mul_ne_zero hxR.ne' (Real.exp_pos _).ne')).mp (hR.trans hR')
  have hcV : ContinuousOn v (Ici 0) :=
    fun s hs => (hu.2 s hs θ).2.continuousWithinAt
  have hcV' : ContinuousOn v (Icc (0 : ℝ) (t : ℝ)) := hcV.mono (fun _ hs => hs.1)
  have hvPos : MapsTo v (Icc (0 : ℝ) (t : ℝ)) (Ioi (0 : ℝ)) := fun s hs => hpos s hs.1 θ hθ
  have hI : IntervalIntegrable (fun s : ℝ => D (v s)) volume 0 (t : ℝ) :=
    (hDc.comp hcV' hvPos).intervalIntegrable_of_Icc t.coe_nonneg
  have hSub : (∫ s in (0 : ℝ)..(t : ℝ), D (v s) - ρ) = J - ρ*(t : ℝ) := by
    rw [intervalIntegral.integral_sub hI (intervalIntegrable_const),intervalIntegral.integral_const]
    simp [J,smul_eq_mul,mul_comm]
  change _ = ENNReal.ofReal (L * Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), D (v s) - ρ)))
  rw [tilted_population_laplace_integral Y ρ x t θ hx
    (actual_population_first_moment Y T ⟨u,hu,hL⟩ hk ρ hρ hn x t hx).1]
  change ENNReal.ofReal (Real.exp (ρ*(t : ℝ)) / (x : ℝ) * A) = _
  rw [he,hSub,neg_sub,Real.exp_sub,Real.exp_neg]
  congr 1
  field_simp [hxR.ne', (Real.exp_pos (-J)).ne']
  <;> ring
