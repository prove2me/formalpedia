-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.clock_ratio_forces_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:37:28.46336+00:00
-- url     : https://prove2.me/submissions/e9e18cc4-ce41-4a77-a386-f9481a2ea348

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_37.hex_48.Thm_Kyprianou_Ch10_Bridges_integrated_small_rate_survival_ratio
import Theorems.hex_de.hex_8f.Thm_Kyprianou_Ch10_Bridges_survival_ratio_bound_forces_integrable_observation
import Theorems.hex_e1.hex_0d.Thm_Kyprianou_Ch10_Bridges_normalized_clock_deficit
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Bridges

theorem solution {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Z : Ω → Time) (hZ : Measurable Z) (x t : Time) (hx : 0 < x) (Φ : Time → Time)
    (hΦ : Tendsto Φ (nhdsWithin (0 : Time) (Ioi 0)) (nhdsWithin (0 : Time) (Ioi 0)))
    (Csets : Set (Set Ω)) (hUniv : univ ∈ Csets)
    (U : Time → Set Ω → Mass)
    (hU : ∀ q : Time, 0 < q → U q univ ≤ 1)
    (hEq : ∀ (q : Time), 0 < q → ∀ A : Set Ω, A ∈ Csets →
      U q A = expNegMass q (t : Mass) *
        ((∫⁻ w in A, 1 - expNegMass (Φ q) (Z w : Mass) ∂μ) /
          (1 - expNegMass (Φ q) (x : Mass)))) :
    Integrable (fun w => (Z w : ℝ)) μ ∧
      ∀ A : Set Ω, A ∈ Csets →
        Tendsto (fun q => U q A) (nhdsWithin (0 : Time) (Ioi 0))
          (nhds (∫⁻ w in A, ENNReal.ofReal ((Z w : ℝ) / (x : ℝ)) ∂μ)) := by
  let l := nhdsWithin (0 : Time) (Ioi 0)
  let c := ENNReal.ofReal (1/2 : ℝ)
  let k := fun q : Time => expNegMass q (t : Mass)
  let D := fun r z : Time => 1 - Real.exp (-((r : ℝ) * (z : ℝ)))
  let G := fun q w => ENNReal.ofReal (D (Φ q) (Z w) / D (Φ q) x)
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hΦ' : ∀ᶠ q in l, 0 < Φ q := hΦ.eventually eventually_mem_nhdsWithin
  have hq' : ∀ᶠ q : Time in l, 0 < q := eventually_mem_nhdsWithin
  have hD (r : Time) (hr : 0 < r) : 0 < D r x :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (by exact_mod_cast hr) hxR)))
  have hlimK : Tendsto k l (nhds 1) := by
    have hc : Continuous (fun q : Time => ENNReal.ofReal (Real.exp (-((q : ℝ) * (t : ℝ))))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa [k,expNegMass] using hc.continuousAt (x := (0 : Time)).tendsto.mono_left nhdsWithin_le_nhds
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hct1 : c < 1 := by
    change ENNReal.ofReal (1/2 : ℝ) < (1 : Mass)
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr (by norm_num)
  have hFactor (q : Time) (hq : 0 < q) (hr : 0 < Φ q) (A : Set Ω) (hA : A ∈ Csets) :
      U q A = k q * (∫⁻ w in A, G q w ∂μ) := by
    have hNorm := (normalized_clock_deficit (μ.restrict A) Z hZ (Φ q) (D (Φ q) x) (hD _ hr)).1
    rw [hEq q hq A hA]
    change k q * _ = k q * _
    congr 1
    rw [hNorm]
    have he : ENNReal.ofReal (D (Φ q) x) = 1 - expNegMass (Φ q) (x : Mass) := by
      simpa only [D,ENNReal.ofReal_one,expNegMass,ENNReal.coe_ne_top,if_false,ENNReal.coe_toReal]
        using ENNReal.ofReal_sub 1 (Real.exp_pos (-(((Φ q) : ℝ) * (x : ℝ)))).le
    rw [he]
  have hBound : ∀ᶠ q : Time in l, (∫⁻ w, G q w ∂μ) ≤ (1 : Mass) / c := by
    filter_upwards [hq',hΦ',hlimK.eventually (lt_mem_nhds hct1)] with q hq hp hctl
    apply (ENNReal.le_div_iff_mul_le (Or.inl hc) (Or.inl hct)).mpr
    have h := hU q hq
    rw [hFactor q hq hp univ hUniv,Measure.restrict_univ] at h
    rw [mul_comm]
    exact (mul_le_mul' hctl.le le_rfl).trans h
  have hI := survival_ratio_bound_forces_integrable_observation μ Z hZ x hx Φ hΦ (1/c)
    (ENNReal.div_ne_top ENNReal.one_ne_top hc) hBound
  refine ⟨hI,?_⟩
  intro A hA
  have hSmall := (integrated_small_rate_survival_ratio (μ.restrict A) Z hZ hI.restrict x hx).comp hΦ
  have hNorm (q : Time) (hp : 0 < Φ q) :
      (∫⁻ w in A, G q w ∂μ) =
      ENNReal.ofReal (∫ w in A, D (Φ q) (Z w) / D (Φ q) x ∂μ) :=
    (normalized_clock_deficit (μ.restrict A) Z hZ (Φ q) (D (Φ q) x) (hD _ hp)).2
  have hLim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hSmall
  have hLim' : Tendsto (fun q => ∫⁻ w in A, G q w ∂μ) l
      (nhds (ENNReal.ofReal (∫ w in A, (Z w : ℝ) / (x : ℝ) ∂μ))) :=
    hLim.congr' (hΦ'.mono fun q hq => (hNorm q hq).symm)
  have hMul := ENNReal.Tendsto.mul hlimK (Or.inl one_ne_zero) hLim' (Or.inr ENNReal.one_ne_top)
  rw [one_mul] at hMul
  rw [← ofReal_integral_eq_lintegral_ofReal (hI.restrict.div_const _) (Eventually.of_forall
    fun w => div_nonneg (Z w).coe_nonneg x.coe_nonneg)]
  exact hMul.congr' (by filter_upwards [hq',hΦ'] with q hq hp; exact (hFactor q hq hp A hA).symm)
