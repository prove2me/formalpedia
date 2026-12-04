-- Prove2me | solution 1 for FiniteEnergyPlane.eventually_norm_fderiv_lt_halfStrip
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T12:25:49.709178+00:00
-- url     : https://prove2.me/submissions/1450f25a-04c8-481f-ab48-92a1fe165636

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_da.hex_ae.Thm_FiniteEnergyPlane_exists_subseq_tendsto_strip_of_gradNorm_le
import Theorems.hex_73.hex_28.Thm_FiniteEnergyPlane_dlambdaEnergy_eq_zero_of_tendsto_fderiv
import Theorems.hex_ab.hex_17.Thm_FiniteEnergyPlane_eq_of_strip_dlambdaEnergy_eq_zero
import Theorems.hex_19.hex_a4.Thm_FiniteEnergyPlane_gradNorm_comp_of_differentiableAt
import Theorems.hex_7d.hex_42.Thm_FiniteEnergyPlane_dlambdaEnergy_comp_add
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_29.hex_32.Thm_FiniteEnergyPlane_isJHolomorphicOn_comp_of_differentiableAt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add



set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem eventually_norm_fderiv_lt_halfStrip_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (v : ℂ → V 1) (s₀ : ℝ)
    (hv : ContDiffOn ℝ ∞ v {z | 0 ≤ z.im ∧ z.im ≤ π ∧ z.re < s₀})
    (hv₀ : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → z.re < s₀ → v z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im ∧ z.im < π ∧ z.re < s₀} v)
    (hb : ∀ x : ℝ, x < s₀ → v x ∈ e '' K ∧ v (x + π * Complex.I) ∈ e '' K)
    (hE : dlambdaEnergy H {z | 0 < z.im ∧ z.im < π ∧ z.re < s₀} v < ⊤) (C : ℝ)
    (hgrad : ∀ z : ℂ, 0 < z.im → z.im < π → z.re < s₀ → gradNorm H v z ≤ C) :
    ∀ ε > 0, ∃ s₁ : ℝ, ∀ z : ℂ, 0 < z.im → z.im < π → z.re < s₁ → ‖fderiv ℝ v z‖ < ε := by
  classical
  obtain ⟨hAC, hprojs, haCs, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  set Sc : Set ℂ := {z : ℂ | 0 ≤ z.im ∧ z.im ≤ π} with hSc
  set So : Set ℂ := {z : ℂ | 0 < z.im ∧ z.im < π} with hSo
  -- open half-strips
  set A : ℝ → Set ℂ := fun t => {z : ℂ | 0 < z.im ∧ z.im < π ∧ z.re < t} with hA
  have hAo : ∀ t, IsOpen (A t) := fun t => by
    have h1 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have h2 : IsOpen {z : ℂ | z.im < π} := isOpen_lt Complex.continuous_im continuous_const
    have h3 : IsOpen {z : ℂ | z.re < t} := isOpen_lt Complex.continuous_re continuous_const
    exact h1.inter (h2.inter h3)
  have hSoo : IsOpen So := by
    have h1 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have h2 : IsOpen {z : ℂ | z.im < π} := isOpen_lt Complex.continuous_im continuous_const
    exact h1.inter h2
  have hSoc : So ⊆ Sc := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hScn : ∀ z ∈ So, Sc ∈ 𝓝 z := fun z hz =>
    Filter.mem_of_superset (hSoo.mem_nhds hz) hSoc
  -- the closed half-strip and differentiability of `v` inside
  set D₀ : Set ℂ := {z : ℂ | 0 ≤ z.im ∧ z.im ≤ π ∧ z.re < s₀} with hD₀
  have hAD : A s₀ ⊆ D₀ := fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2⟩
  have hDn : ∀ z ∈ A s₀, D₀ ∈ 𝓝 z := fun z hz =>
    Filter.mem_of_superset ((hAo s₀).mem_nhds hz) hAD
  have hdV : ∀ z ∈ A s₀, DifferentiableAt ℝ v z := fun z hz =>
    (hv.differentiableOn (by simp) z (hAD hz)).differentiableAt (hDn z hz)
  have hdA : ∀ z ∈ A s₀, DifferentiableAt ℝ (fun y => aCoord H (v y)) z := fun z hz =>
    ((haCs.comp hv fun y hy => hv₀ y hy.1 hy.2.1 hy.2.2).differentiableOn (by simp) z
      (hAD hz)).differentiableAt (hDn z hz)
  have hdP : ∀ z ∈ A s₀, DifferentiableAt ℝ (fun y => proj H (v y)) z := fun z hz =>
    ((hprojs.comp hv fun y hy => hv₀ y hy.1 hy.2.1 hy.2.2).differentiableOn (by simp) z
      (hAD hz)).differentiableAt (hDn z hz)
  -- tail of the dλ-energy
  set μ : Measure ℂ := volume.withDensity (fun z => ENNReal.ofReal (dlambdaDensity H v z))
    with hμ
  have hμA : ∀ t, μ (A t) = dlambdaEnergy H (A t) v := fun t =>
    withDensity_apply _ (hAo t).measurableSet
  have htail : ∀ η : ℝ≥0∞, 0 < η → ∃ t : ℝ, μ (A t) < η := by
    intro η hη
    set B : ℕ → Set ℂ := fun n => A (s₀ - n) with hB
    have hBm : ∀ n, NullMeasurableSet (B n) μ := fun n =>
      (hAo _).measurableSet.nullMeasurableSet
    have hBa : Antitone B := fun n m hnm z hz =>
      ⟨hz.1, hz.2.1, lt_of_lt_of_le hz.2.2 (by
        have : (n : ℝ) ≤ m := by exact_mod_cast hnm
        linarith)⟩
    have hBf : ∃ n, μ (B n) ≠ ⊤ := ⟨0, by
      simp only [hB, Nat.cast_zero, sub_zero]; rw [hμA]; exact hE.ne⟩
    have hBi : (⋂ n, B n) = ∅ := by
      ext z
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
      obtain ⟨n, hn⟩ := exists_nat_gt (s₀ - z.re)
      exact ⟨n, fun h => by have := h.2.2; linarith⟩
    have ht := tendsto_measure_iInter_atTop hBm hBa hBf
    rw [hBi, measure_empty] at ht
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hη)).exists
    exact ⟨s₀ - n, hn⟩
  intro ε hε
  by_contra hcon
  push_neg at hcon
  choose z hz0 hzπ hzre hzε using fun k : ℕ => hcon (min s₀ (-(k : ℝ)))
  set s : ℕ → ℝ := fun k => (z k).re with hs
  have hsk : ∀ k, s k < -(k : ℝ) := fun k => (hzre k).trans_le (min_le_right _ _)
  have hss : ∀ k, s k < s₀ := fun k => (hzre k).trans_le (min_le_left _ _)
  have hsbot : Tendsto s atTop atBot := by
    refine tendsto_atBot.2 fun b => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (-b)
    filter_upwards [eventually_ge_atTop N] with k hk
    have : (N : ℝ) ≤ k := by exact_mod_cast hk
    linarith [hsk k]
  set f : ℕ → ℂ → V 1 := fun k ζ => v (ζ + (s k : ℂ)) with hf
  set R : ℕ → ℝ := fun k => s₀ - s k with hR
  have hRt : Tendsto R atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [tendsto_atBot.1 hsbot (s₀ - b)] with k hk
    simp only [hR]; linarith
  have hshift : ∀ k (ζ : ℂ), (ζ + (s k : ℂ)).im = ζ.im ∧ (ζ + (s k : ℂ)).re = ζ.re + s k :=
    fun k ζ => by simp
  -- hypotheses of the strip compactness lemma
  have hfv : ∀ k, ContDiffOn ℝ ∞ (f k) {ζ | 0 ≤ ζ.im ∧ ζ.im ≤ π ∧ ζ.re < R k} := fun k =>
    hv.comp ((contDiff_id.add contDiff_const).contDiffOn) fun ζ hζ => by
      obtain ⟨h1, h2⟩ := hshift k ζ
      refine ⟨?_, ?_, ?_⟩
      · show 0 ≤ (ζ + (s k : ℂ)).im
        rw [h1]; exact hζ.1
      · show (ζ + (s k : ℂ)).im ≤ π
        rw [h1]; exact hζ.2.1
      · show (ζ + (s k : ℂ)).re < s₀
        rw [h2]
        have := hζ.2.2; simp only [hR] at this; linarith
  have hf0 : ∀ k, ∀ ζ : ℂ, 0 ≤ ζ.im → ζ.im ≤ π → ζ.re < R k → f k ζ ≠ 0 :=
    fun k ζ h0 h1 h2 => by
      obtain ⟨e1, e2⟩ := hshift k ζ
      refine hv₀ _ (by rw [e1]; exact h0) (by rw [e1]; exact h1) ?_
      rw [e2]; simp only [hR] at h2; linarith
  have hmemA : ∀ k (ζ : ℂ), 0 < ζ.im → ζ.im < π → ζ.re < R k → ζ + (s k : ℂ) ∈ A s₀ :=
    fun k ζ h0 h1 h2 => by
      obtain ⟨e1, e2⟩ := hshift k ζ
      refine ⟨by rw [e1]; exact h0, by rw [e1]; exact h1, ?_⟩
      rw [e2]; simp only [hR] at h2; linarith
  have hfhol : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J)
      {ζ | 0 < ζ.im ∧ ζ.im < π ∧ ζ.re < R k} (f k) := fun k =>
    isJHolomorphicOn_comp_of_differentiableAt (Jtilde H J) (A s₀) _ v hhol
      (fun y hy => hAC.2.2 (v y) (hv₀ y hy.1.le hy.2.1.le hy.2.2)) (fun ζ => ζ + (s k : ℂ))
      (fun ζ hζ => ⟨(differentiableAt_id.add_const _), hmemA k ζ hζ.1 hζ.2.1 hζ.2.2⟩)
  have hfb : ∀ k, ∀ x : ℝ, x < R k → f k x ∈ e '' K ∧ f k (x + π * Complex.I) ∈ e '' K := by
    intro k x hx
    have hx' : x + s k < s₀ := by simp only [hR] at hx; linarith
    obtain ⟨h1, h2⟩ := hb (x + s k) hx'
    constructor
    · simp only [hf]; push_cast at h1 ⊢; exact h1
    · simp only [hf]
      have : (x : ℂ) + π * Complex.I + (s k : ℂ) = ((x + s k : ℝ) : ℂ) + π * Complex.I := by
        push_cast; ring
      rw [this]; exact h2
  have hfg : ∀ k, ∀ ζ : ℂ, 0 < ζ.im → ζ.im < π → ζ.re < R k → gradNorm H (f k) ζ ≤ C := by
    intro k ζ h0 h1 h2
    have hm := hmemA k ζ h0 h1 h2
    have hg := gradNorm_comp_of_differentiableAt H v (fun ζ => ζ + (s k : ℂ)) ζ
      (differentiableAt_id.add_const _) (hdA _ hm) (hdP _ hm)
    have hd : deriv (fun ζ : ℂ => ζ + (s k : ℂ)) ζ = 1 := by
      rw [deriv_add_const, deriv_id'']
    have hgv : gradNorm H (f k) ζ = gradNorm H v (ζ + (s k : ℂ)) := by
      rw [show gradNorm H (f k) ζ = gradNorm H (fun ζ => v (ζ + (s k : ℂ))) ζ from rfl, hg, hd,
        norm_one, one_mul]
    rw [hgv]
    exact hgrad _ hm.1 hm.2.1 hm.2.2
  obtain ⟨φ, hφ, w, hwc, hw0, hwhol, hwb, hwg, hconv⟩ :=
    exists_subseq_tendsto_strip_of_gradNorm_le H hH J hJ e ρ he K hK hKρ hK₀ f R hRt hfv hf0
      hfhol hfb C hfg
  -- pointwise convergence of values and first derivatives at interior points
  have hlim : ∀ ζ ∈ So, Tendsto (fun j => f (φ j) ζ) atTop (𝓝 (w ζ)) := by
    intro ζ hζ
    have h := (hconv {ζ} (Set.singleton_subset_iff.2 (hSoc hζ)) isCompact_singleton 0).tendsto_at
      (Set.mem_singleton ζ)
    have h' := ((continuousMultilinearCurryFin0 ℝ ℂ (V 1)).continuous.tendsto _).comp h
    have e0 : ∀ g : ℂ → V 1,
        continuousMultilinearCurryFin0 ℝ ℂ (V 1) (iteratedFDerivWithin ℝ 0 g Sc ζ) = g ζ :=
      fun g => by rw [continuousMultilinearCurryFin0_apply, iteratedFDerivWithin_zero_apply]
    rw [Function.comp_def, e0 w] at h'
    exact h'.congr fun j => e0 (f (φ j))
  have hfderivW : ∀ (g : ℂ → V 1) (ζ : ℂ), ζ ∈ So →
      continuousMultilinearCurryFin1 ℝ ℂ (V 1) (iteratedFDerivWithin ℝ 1 g Sc ζ) =
        fderiv ℝ g ζ := by
    intro g ζ hζ
    refine ContinuousLinearMap.ext fun y => ?_
    rw [continuousMultilinearCurryFin1_apply,
      iteratedFDerivWithin_one_apply (uniqueDiffWithinAt_of_mem_nhds (hScn ζ hζ)),
      fderivWithin_of_mem_nhds (hScn ζ hζ)]
    simp
  have hdlim : ∀ ζ ∈ So, Tendsto (fun j => fderiv ℝ (f (φ j)) ζ) atTop (𝓝 (fderiv ℝ w ζ)) := by
    intro ζ hζ
    have h := (hconv {ζ} (Set.singleton_subset_iff.2 (hSoc hζ)) isCompact_singleton 1).tendsto_at
      (Set.mem_singleton ζ)
    have h' := ((continuousMultilinearCurryFin1 ℝ ℂ (V 1)).continuous.tendsto _).comp h
    rw [Function.comp_def, hfderivW w ζ hζ] at h'
    exact h'.congr fun j => hfderivW (f (φ j)) ζ hζ
  -- the limit has vanishing dλ-energy on the open strip
  have hRφ : Tendsto (fun j => R (φ j)) atTop atTop := hRt.comp hφ.tendsto_atTop
  have hsφ : Tendsto (fun j => s (φ j)) atTop atBot := hsbot.comp hφ.tendsto_atTop
  have hzeroT : ∀ T : ℝ, dlambdaEnergy H (A T) w = 0 := by
    intro T
    refine dlambdaEnergy_eq_zero_of_tendsto_fderiv H hH (A T) (hAo T) (fun j => f (φ j)) w ?_
      (fun ζ hζ => (hwc.differentiableOn (by simp) ζ (hSoc ⟨hζ.1, hζ.2.1⟩)).differentiableAt
        (hScn ζ ⟨hζ.1, hζ.2.1⟩))
      (fun ζ hζ => hw0 ζ hζ.1.le hζ.2.1.le) (fun ζ hζ => hlim ζ ⟨hζ.1, hζ.2.1⟩)
      (fun ζ hζ => hdlim ζ ⟨hζ.1, hζ.2.1⟩) ?_
    · filter_upwards [hRφ.eventually_gt_atTop T] with j hj ζ hζ
      have hm := hmemA (φ j) ζ hζ.1 hζ.2.1 (hζ.2.2.trans hj)
      have h := (hdV _ hm).comp ζ (differentiableAt_id.add_const (s (φ j) : ℂ))
      exact h
    · rw [ENNReal.tendsto_nhds_zero]
      intro η hη
      obtain ⟨t, ht⟩ := htail η hη
      filter_upwards [tendsto_atBot.1 hsφ (t - T)] with j hj
      have heq := dlambdaEnergy_comp_add H v (s (φ j) : ℂ) (A T)
      have hsub : (fun y => y + (s (φ j) : ℂ)) '' A T ⊆ A t := by
        rintro _ ⟨ζ, hζ, rfl⟩
        obtain ⟨e1, e2⟩ := hshift (φ j) ζ
        refine ⟨by rw [e1]; exact hζ.1, by rw [e1]; exact hζ.2.1, ?_⟩
        rw [e2]; linarith [hζ.2.2]
      calc dlambdaEnergy H (A T) (f (φ j)) = dlambdaEnergy H
            ((fun y => y + (s (φ j) : ℂ)) '' A T) v := heq
        _ ≤ dlambdaEnergy H (A t) v := lintegral_mono_set hsub
        _ = μ (A t) := (hμA t).symm
        _ ≤ η := ht.le
  have hzero : dlambdaEnergy H So w = 0 := by
    set ν : Measure ℂ := volume.withDensity (fun z => ENNReal.ofReal (dlambdaDensity H w z))
    have hν : ∀ S : Set ℂ, MeasurableSet S → ν S = dlambdaEnergy H S w := fun S hS =>
      withDensity_apply _ hS
    have hcov : So ⊆ ⋃ n : ℕ, A n := by
      intro ζ hζ
      obtain ⟨n, hn⟩ := exists_nat_gt ζ.re
      exact Set.mem_iUnion.2 ⟨n, hζ.1, hζ.2, hn⟩
    have h0 : ν (⋃ n : ℕ, A n) = 0 :=
      measure_iUnion_null fun n => by rw [hν _ (hAo _).measurableSet]; exact hzeroT n
    rw [← hν _ hSoo.measurableSet]
    exact measure_mono_null hcov h0
  -- the limit is constant
  have hwS : ∀ x : ℝ, w x ∈ energySurface H ∧ w (x + π * Complex.I) ∈ energySurface H := by
    intro x
    obtain ⟨⟨a, ha, h1⟩, ⟨b, hb', h2⟩⟩ := hwb x
    exact ⟨h1 ▸ he.2.2.1 (hKρ ha), h2 ▸ he.2.2.1 (hKρ hb')⟩
  have hconst := eq_of_strip_dlambdaEnergy_eq_zero H hH J hJ w hwc
    (fun ζ h0 h1 => hw0 ζ h0 h1) hwhol hwS C (fun ζ h0 h1 => hwg ζ h0 h1) hzero
  have hw1 : ∀ ζ ∈ Sc, iteratedFDerivWithin ℝ 1 w Sc ζ = 0 := by
    intro ζ hζ
    have hc : Set.EqOn w (fun _ => w 0) Sc := fun y hy =>
      hconst y 0 hy.1 hy.2 (by simp) (by simp [Real.pi_pos.le])
    rw [iteratedFDerivWithin_congr hc hζ, iteratedFDerivWithin_const_of_ne one_ne_zero]
    rfl
  -- the bad points
  set Q : Set ℂ := (fun t : ℝ => (t : ℂ) * Complex.I) '' Set.Icc 0 π with hQ
  have hQc : IsCompact Q := isCompact_Icc.image (by fun_prop)
  have hQS : Q ⊆ Sc := by
    rintro _ ⟨t, ht, rfl⟩
    simp only [hSc, Set.mem_setOf_eq, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero]
    exact ⟨ht.1, ht.2⟩
  have hU := (hconv Q hQS hQc 1)
  rw [Metric.tendstoUniformlyOn_iff] at hU
  obtain ⟨j, hj⟩ := (hU ε hε).exists
  set k := φ j
  set ζ : ℂ := ((z k).im : ℂ) * Complex.I with hζ
  have hζQ : ζ ∈ Q := ⟨(z k).im, ⟨(hz0 k).le, (hzπ k).le⟩, rfl⟩
  have hζS : ζ ∈ So := by
    refine ⟨?_, ?_⟩ <;> simp [hζ, hz0 k, hzπ k]
  have hd := hj ζ hζQ
  rw [hw1 ζ (hQS hζQ), dist_zero_left] at hd
  have hn1 : ‖iteratedFDerivWithin ℝ 1 (f k) Sc ζ‖ = ‖fderiv ℝ v (z k)‖ := by
    rw [norm_iteratedFDerivWithin_one _ (uniqueDiffWithinAt_of_mem_nhds (hScn ζ hζS)),
      fderivWithin_of_mem_nhds (hScn ζ hζS)]
    have : ζ + (s k : ℂ) = z k := by
      apply Complex.ext <;> simp [hζ, hs]
    rw [show f k = fun ζ => v (ζ + (s k : ℂ)) from rfl, fderiv_comp_add_right, this]
  rw [hn1] at hd
  exact absurd (hzε k) (not_le.2 hd)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (v : ℂ → V 1) (s₀ : ℝ)
    (hv : ContDiffOn ℝ ∞ v {z | 0 ≤ z.im ∧ z.im ≤ π ∧ z.re < s₀})
    (hv₀ : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → z.re < s₀ → v z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im ∧ z.im < π ∧ z.re < s₀} v)
    (hb : ∀ x : ℝ, x < s₀ → v x ∈ e '' K ∧ v (x + π * Complex.I) ∈ e '' K)
    (hE : dlambdaEnergy H {z | 0 < z.im ∧ z.im < π ∧ z.re < s₀} v < ⊤) (C : ℝ)
    (hgrad : ∀ z : ℂ, 0 < z.im → z.im < π → z.re < s₀ → gradNorm H v z ≤ C) :
    ∀ ε > 0, ∃ s₁ : ℝ, ∀ z : ℂ, 0 < z.im → z.im < π → z.re < s₁ → ‖fderiv ℝ v z‖ < ε :=
  eventually_norm_fderiv_lt_halfStrip_aux H hH J hJ e ρ he K hK hKρ hK₀ v s₀ hv hv₀ hhol hb hE C hgrad
