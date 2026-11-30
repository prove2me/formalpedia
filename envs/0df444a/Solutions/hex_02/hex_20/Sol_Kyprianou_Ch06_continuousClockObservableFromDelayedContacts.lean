-- Prove2me | solution 1 for Kyprianou.Ch06.continuousClockObservableFromDelayedContacts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:07:17.968784+00:00
-- url     : https://prove2.me/submissions/f6b11d5f-7d1c-4b63-97dc-a74385d582c7

import Theorems.hex_7b.hex_95.Thm_Kyprianou_Ch06_observableDelayedMeshVarianceBound
import Theorems.hex_d3.hex_a1.Thm_Kyprianou_Ch06_observableVersionFromDiagonalRewardApproximation
import Theorems.hex_15.hex_83.Thm_Kyprianou_Ch06_continuousClockFiniteHorizonGeometricTail
import Theorems.hex_15.hex_cd.Thm_Kyprianou_Ch06_integrableOfGeometricGridTail
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Continuous regenerative local time has a version observable in any
right-continuous filtration observing all deterministic delayed contacts. -/
theorem solution {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F G : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (hG : IsFiltration G) (hGR : IsRightContinuousFiltration G)
    (hC : ∀ a : NNReal, IsStopTime G (fun w =>
      sInf ((fun t : NNReal => (t:WithTop NNReal)) ''
        {t | a ≤ t ∧ t ∈ MaximumContactTimes X w})))
    (r : NNReal) :
    ∃ V : Omega → NNReal, @Measurable Omega NNReal (G r) inferInstance V ∧
      V =ᵐ[P] L r := by
  classical
  obtain ⟨a,ha,rho,hrho,htail⟩ := continuousClockFiniteHorizonGeometricTail P F X L hX hL hCont (r+1)
  have hInt : Integrable (fun w => (L (r+1) w:ℝ)) P :=
    integrableOfGeometricGridTail P (L (r+1))
      ((hL.2.2.1 (r+1)).mono (hL.1.2 (r+1)) le_rfl) a ha rho hrho htail
  let d (k : ℕ) : NNReal := 1/((k:NNReal)+1)
  let delta (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hdpos (k : ℕ) : 0 < d k := by dsimp [d]; positivity
  have hd1 (k : ℕ) : d k ≤ 1 := by
    dsimp [d]
    apply div_le_one (by positivity) |>.mpr
    simp
  have hd0 : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hdelta (n : ℕ) : 0 < delta n := by dsimp [delta]; positivity
  have hdelta0 : Tendsto delta atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let N (k : ℕ) := ⌈(r+d k)/d k⌉₊
  have hN (k : ℕ) : r+d k ≤ (N k:NNReal)*d k :=
    (div_le_iff₀ (hdpos k)).mp (Nat.le_ceil _)
  have hmesh (n k : ℕ) := observableDelayedMeshVarianceBound P F G X L hX hL hCont hG hGR hC
    r (d k) (hd1 k) (N k) (hN k) (delta n) (hdelta n).le hInt
  choose f Z hf hZm hSq hVar hbound using hmesh
  have hlim (n : ℕ) : ∀ᵐ w ∂P, Tendsto (fun k => Z n k w) atTop (𝓝 (L r w:ℝ)) := by
    filter_upwards [hCont,ae_all_iff.mpr (hbound n)] with w hc hw
    have huc : UniformContinuousOn (fun t => (L t w:ℝ)) (Icc 0 (r+1)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous (NNReal.continuous_coe.comp hc.1).continuousOn
    obtain ⟨eps,heps,huc'⟩ := Metric.uniformContinuousOn_iff.mp huc (delta n) (hdelta n)
    have hdr : Tendsto (fun k => (d k:ℝ)) atTop (𝓝 0) := by
      simpa using NNReal.tendsto_coe.mpr hd0
    have heps' : ∀ᶠ k in atTop, (d k:ℝ) < eps := hdr.eventually_lt_const heps
    have hlo : ∀ᶠ k in atTop, (L r w:ℝ) ≤ Z n k w := by
      filter_upwards [heps'] with k hk
      apply (hw k).2.2
      intro a ha
      have ha' : a ∈ Icc 0 (r+1) := ⟨zero_le,ha.trans (le_add_of_nonneg_right zero_le)⟩
      have had : a+d k ∈ Icc 0 (r+1) := ⟨zero_le,add_le_add ha (hd1 k)⟩
      have hdist : dist (a+d k) a < eps := by
        rw [NNReal.dist_eq,NNReal.coe_add,add_sub_cancel_left,abs_of_nonneg (NNReal.coe_nonneg _)]
        exact hk
      have hh := huc' (a+d k) had a ha' hdist
      rw [Real.dist_eq] at hh
      exact (le_abs_self _).trans hh.le
    have hhi : ∀ᶠ k in atTop, Z n k w ≤ (L (r+d k) w:ℝ) :=
      Eventually.of_forall fun k => (hw k).2.1
    have htop : Tendsto (fun k => (L (r+d k) w:ℝ)) atTop (𝓝 (L r w:ℝ)) := by
      apply (NNReal.continuous_coe.comp hc.1).continuousAt.tendsto.comp
      simpa using hd0.const_add r
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop hlo hhi
  obtain ⟨g,hg,hgeq⟩ := observableVersionFromDiagonalRewardApproximation P (G r) (hG.2 r)
    f Z (fun w => (L r w:ℝ)) delta hdelta hdelta0 (∫ w, (L (r+1) w:ℝ) ∂P)
    hf (fun n k => (hZm n k).aestronglyMeasurable) hlim hSq hVar
  refine ⟨fun w => (g w).toNNReal,measurable_real_toNNReal.comp hg,?_⟩
  filter_upwards [hgeq] with w hw
  rw [hw,Real.toNNReal_coe]
