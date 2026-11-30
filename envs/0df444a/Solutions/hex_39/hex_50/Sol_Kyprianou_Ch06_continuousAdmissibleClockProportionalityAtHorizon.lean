-- Prove2me | solution 1 for Kyprianou.Ch06.continuousAdmissibleClockProportionalityAtHorizon
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:28:03.056139+00:00
-- url     : https://prove2.me/submissions/551f0f59-9cb5-4c39-ab8f-03f8f5090e6d

import Theorems.hex_5e.hex_ec.Thm_Kyprianou_Ch06_explicitDelayedContactCompensatorVariance
import Theorems.hex_13.hex_e6.Thm_Kyprianou_Ch06_finiteFamilyDiagonalRewardConvergence
import Theorems.hex_a0.hex_98.Thm_Kyprianou_Ch06_commonCountLimitProportionality
import Theorems.hex_15.hex_83.Thm_Kyprianou_Ch06_continuousClockFiniteHorizonGeometricTail
import Theorems.hex_15.hex_cd.Thm_Kyprianou_Ch06_integrableOfGeometricGridTail
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Two continuous admissible clocks on the same maximum contact set have
a common deterministic ratio fixed by the means at a positive reference horizon. -/
theorem solution {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F G : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L L' : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hL' : IsAdmissibleLocalTimeAtMaximum P F X L')
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (hCont' : ∀ᵐ w ∂P, Continuous (fun t => L' t w) ∧ L' 0 w = 0)
    (hG : IsFiltration G) (hGR : IsRightContinuousFiltration G)
    (hC : ∀ a : NNReal, IsStopTime G (fun w =>
      sInf ((fun t : NNReal => (t:WithTop NNReal)) ''
        {t | a ≤ t ∧ t ∈ MaximumContactTimes X w})))
    (r0 r : NNReal)
    (hpos : 0 < P {w | 0 < (L r0 w:ℝ)})
    (hmean : 0 < ∫ w, (L r0 w:ℝ) ∂P) :
    0 ≤ (∫ w, (L' r0 w:ℝ) ∂P)/(∫ w, (L r0 w:ℝ) ∂P) ∧
      ∀ᵐ w ∂P, (L' r w:ℝ) =
        ((∫ x, (L' r0 x:ℝ) ∂P)/(∫ x, (L r0 x:ℝ) ∂P))*(L r w:ℝ) := by
  classical
  let H (b : Bool) := if b then L' else L
  let R (b : Bool) := if b then r else r0
  have hH (b : Bool) : IsAdmissibleLocalTimeAtMaximum P F X (H b) := by
    cases b <;> simp [H,hL,hL']
  have hHc (b : Bool) : ∀ᵐ w ∂P, Continuous (fun t => H b t w) ∧ H b 0 w = 0 := by
    cases b <;> simp [H,hCont,hCont']
  let I := Bool × Bool
  have hInt (i : I) : Integrable (fun w => (H i.1 (R i.2+1) w:ℝ)) P := by
    obtain ⟨a,ha,rho,hrho,htail⟩ := continuousClockFiniteHorizonGeometricTail
      P F X (H i.1) hX (hH i.1) (hHc i.1) (R i.2+1)
    exact integrableOfGeometricGridTail P (H i.1 (R i.2+1))
      (((hH i.1).2.2.1 _).mono ((hH i.1).1.2 _) le_rfl) a ha rho hrho htail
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
  let N (b : Bool) (k : ℕ) := ⌈(R b+d k)/d k⌉₊
  have hN (b : Bool) (k : ℕ) : R b+d k ≤ (N b k:NNReal)*d k :=
    (div_le_iff₀ (hdpos k)).mp (Nat.le_ceil _)
  let U (k : ℕ) : ℕ → Omega → WithTop NNReal := Nat.rec (fun _ => 0)
      (fun _ A w => sInf ((fun t : NNReal => (t:WithTop NNReal)) ''
        {t | A w+(d k:WithTop NNReal) < (t:WithTop NNReal) ∧
          t ∈ MaximumContactTimes X w}))
  let a (b : Bool) (n k : ℕ) := ∫ w, min (delta n) (H b (d k) w:ℝ) ∂P
  let f (i : I) (n k : ℕ) (w : Omega) :=
    ∑ j ∈ Finset.range (N i.2 k), @ite ℝ (U k j w ≤ (R i.2:WithTop NNReal))
      (Classical.propDecidable _) (a i.1 n k) 0
  have hmesh (i : I) (n k : ℕ) : ∃ Z : Omega → ℝ,
      @Measurable Omega ℝ (G (R i.2)) inferInstance (f i n k) ∧
      Measurable Z ∧ Integrable (fun w => (f i n k w-Z w)^2) P ∧
      (∫ w, (f i n k w-Z w)^2 ∂P) ≤ delta n * ∫ w, (H i.1 (R i.2+1) w:ℝ) ∂P ∧
      ∀ᵐ w ∂P, 0 ≤ Z w ∧ Z w ≤ (H i.1 (R i.2+d k) w:ℝ) ∧
        ((∀ t : NNReal, t ≤ R i.2 →
           (H i.1 (t+d k) w:ℝ)-(H i.1 t w:ℝ) ≤ delta n) → (H i.1 (R i.2) w:ℝ) ≤ Z w) :=
    explicitDelayedContactCompensatorVariance P F G X (H i.1) hX (hH i.1) (hHc i.1)
      hG hGR hC (R i.2) (d k) (hd1 k) (N i.2 k) (hN i.2 k) (delta n) (hdelta n).le (hInt i)
  choose Z hf hZm hSq hVar hbound using hmesh
  have hlim (i : I) (n : ℕ) : ∀ᵐ w ∂P,
      Tendsto (fun k => Z i n k w) atTop (𝓝 (H i.1 (R i.2) w:ℝ)) := by
    filter_upwards [hHc i.1,ae_all_iff.mpr (hbound i n)] with w hc hw
    have huc : UniformContinuousOn (fun t => (H i.1 t w:ℝ)) (Icc 0 (R i.2+1)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous (NNReal.continuous_coe.comp hc.1).continuousOn
    obtain ⟨eps,heps,huc'⟩ := Metric.uniformContinuousOn_iff.mp huc (delta n) (hdelta n)
    have hdr : Tendsto (fun k => (d k:ℝ)) atTop (𝓝 0) := by
      simpa using NNReal.tendsto_coe.mpr hd0
    have heps' : ∀ᶠ k in atTop, (d k:ℝ) < eps := hdr.eventually_lt_const heps
    have hlo : ∀ᶠ k in atTop, (H i.1 (R i.2) w:ℝ) ≤ Z i n k w := by
      filter_upwards [heps'] with k hk
      apply (hw k).2.2
      intro t ht
      have ht' : t ∈ Icc 0 (R i.2+1) := ⟨zero_le,ht.trans (le_add_of_nonneg_right zero_le)⟩
      have htd : t+d k ∈ Icc 0 (R i.2+1) := ⟨zero_le,add_le_add ht (hd1 k)⟩
      have hdist : dist (t+d k) t < eps := by
        rw [NNReal.dist_eq,NNReal.coe_add,add_sub_cancel_left,abs_of_nonneg (NNReal.coe_nonneg _)]
        exact hk
      have hh := huc' (t+d k) htd t ht' hdist
      rw [Real.dist_eq] at hh
      exact (le_abs_self _).trans hh.le
    have hhi : ∀ᶠ k in atTop, Z i n k w ≤ (H i.1 (R i.2+d k) w:ℝ) :=
      Eventually.of_forall fun k => (hw k).2.1
    have htop : Tendsto (fun k => (H i.1 (R i.2+d k) w:ℝ)) atTop (𝓝 (H i.1 (R i.2) w:ℝ)) := by
      apply (NNReal.continuous_coe.comp hc.1).continuousAt.tendsto.comp
      simpa using hd0.const_add (R i.2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop hlo hhi
  obtain ⟨K,ns,hm,hAE⟩ := finiteFamilyDiagonalRewardConvergence P f Z
    (fun i w => (H i.1 (R i.2) w:ℝ)) delta hdelta hdelta0
    (fun i => ∫ w, (H i.1 (R i.2+1) w:ℝ) ∂P)
    (fun i n k => (hZm i n k).aestronglyMeasurable) hlim hSq hVar
  let A (b : Bool) (n : ℕ) := a b (ns n) (K (ns n))
  let B (b : Bool) (n : ℕ) (w : Omega) :=
    ∑ j ∈ Finset.range (N b (K (ns n))),
      @ite ℝ (U (K (ns n)) j w ≤ (R b:WithTop NNReal)) (Classical.propDecidable _) 1 0
  have he (i : I) (n : ℕ) (w : Omega) : f i (ns n) (K (ns n)) w = A i.1 n * B i.2 n w := by
    unfold f A B
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    split <;> simp_all
  have hAE' : ∀ᵐ w ∂P, ∀ i : I, Tendsto
      (fun n => A i.1 n * B i.2 n w) atTop (nhds (H i.1 (R i.2) w:ℝ)) := by
    filter_upwards [hAE] with w hw
    intro i
    simpa only [← he i] using hw i
  have hRef : ∀ᵐ w ∂P, Tendsto (fun n => A false n * B false n w) atTop (nhds (L r0 w:ℝ)) ∧
      Tendsto (fun n => A true n * B false n w) atTop (nhds (L' r0 w:ℝ)) := by
    filter_upwards [hAE'] with w hw
    exact ⟨by simpa [H,R] using hw (false,false),by simpa [H,R] using hw (true,false)⟩
  have hOther : ∀ᵐ w ∂P, Tendsto (fun n => A false n * B true n w) atTop (nhds (L r w:ℝ)) ∧
      Tendsto (fun n => A true n * B true n w) atTop (nhds (L' r w:ℝ)) := by
    filter_upwards [hAE'] with w hw
    exact ⟨by simpa [H,R] using hw (false,true),by simpa [H,R] using hw (true,true)⟩
  exact commonCountLimitProportionality P (A false) (A true) (B false) (B true)
    (fun w => (L r0 w:ℝ)) (fun w => (L' r0 w:ℝ))
    (fun w => (L r w:ℝ)) (fun w => (L' r w:ℝ)) hRef hOther hpos
    (Eventually.of_forall fun w => NNReal.coe_nonneg _) hmean
