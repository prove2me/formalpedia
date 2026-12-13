-- Prove2me | solution 1 for KLP2012.Bridges.switchPolicyPostValue
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:52:25.167052+00:00
-- url     : https://prove2.me/submissions/e5a6984f-8347-470b-8621-059e4264b67f

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_c8.hex_1c.Thm_KLP2012_Bridges_capPostHorizonCash
import Theorems.hex_da.hex_3a.Thm_KLP2012_Bridges_expectedFuturePathReward
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (U : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (hs : 0<s) (hUs : Measurable[𝓕 s] (U s))
    (q δ : ℝ) (hδ : 0≤δ) (hq : 0<q)
    (F : ℝ × (ℝ≥0 → ℝ) → ℝ) (hFm : Measurable F)
    (hFB : ∀ p,0≤F p ∧ F p≤δ/q)
    (v : ℝ → ℝ)
    (hMean : ∀ z≥0,(∫ ξ,F (z,fun u=>X.X u ξ) ∂P)=v z)
    (hTail : ∀ ω u,U (s+u) ω=U s ω+(X.X (s+u) ω-X.X s ω)-δ*(u:ℝ))
    (hF : ∀ z w,(∀ u,ContinuousWithinAt w (Ici u) u) → F (z,w) =
      ∫ t in {t : ℝ|0≤t ∧ ENNReal.ofReal t<
        lower (fun u (_ : Unit)=>z+w u-δ*(u:ℝ)) 0 ()},Real.exp (-q*t)*δ)
    (hA : MeasurableSet[𝓕 s] {ω : Ω | ∀ u : ℝ≥0, 0 < u → u ≤ s → 0 ≤ U u ω}) :
    let A := {ω : Ω | ∀ u : ℝ≥0, 0 < u → u ≤ s → 0 ≤ U u ω}
    (∫ ω,∫ t in {t : ℝ | (s:ℝ)<t ∧ ENNReal.ofReal t < lower U 0 ω},Real.exp (-q*t)*δ ∂volume ∂P) =
      Real.exp (-q*(s:ℝ))*(∫ ω in A,v (U s ω) ∂P) := by
  intro A
  let Y (ω : Ω) (u : ℝ≥0) := X.X (s+u) ω-X.X s ω
  have hY (ω : Ω) (u : ℝ≥0) : ContinuousWithinAt (Y ω) (Ici u) u := by
    have hh : ContinuousWithinAt (fun v : ℝ≥0=> s+v) (Ici u) u :=
      (continuous_const.add continuous_id).continuousWithinAt
    exact (((X.rightCont ω (s+u)).comp hh (fun v hv=>mem_Ici.mpr (add_le_add_right (mem_Ici.mp hv) s)))).sub continuousWithinAt_const
  have hPath (ω : Ω) := KLP2012.Bridges.capPostHorizonCash U s Y q δ F hTail
    (fun z=>hF (U s z) (Y z) (hY z)) ω
  simp_rw [hPath]
  rw [integral_indicator (𝓕.le s _ hA),integral_const_mul]
  have hB (p : ℝ×(ℝ≥0 → ℝ)) : ‖F p‖≤δ/q := by rw [Real.norm_eq_abs,abs_of_nonneg (hFB p).1]; exact (hFB p).2
  rw [KLP2012.Bridges.expectedFuturePathReward X s (U s) hUs A hA F hFm (δ/q) (div_nonneg hδ hq.le) hB]
  congr 1
  exact setIntegral_congr_fun (𝓕.le s _ hA) (fun ω hω=>hMean _ (hω s hs le_rfl))
