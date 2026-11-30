-- Prove2me | solution 1 for Kyprianou.Ch05.discountedHitNearZeroHighValueV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:43:22.227413+00:00
-- url     : https://prove2.me/submissions/37a58a58-2d95-48a9-88d6-455cda8f39cb

import Mathlib
open MeasureTheory Filter Set Function Topology
open scoped ENNReal
set_option autoImplicit false

/-- If all sufficiently small nonzero values of h are below a, then almost surely the values sampled at Z_n are eventually below a. Reverse Fatou bounds the limiting expectation by a, contradicting its convergence to h(0)>a. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → ℝ) (hb : ∀ x, h x ∈ Icc (0 : ℝ) 1)
    (Z : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (fun ω => ENNReal.ofReal (h (Z n ω))))
    (hnz : ∀ᵐ ω ∂P, ∀ n, Z n ω ≠ 0)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (nhds 0))
    (a : ℝ) (ha : 0 < a) (ha0 : a < h 0)
    (hmean : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (h (Z n ω)) ∂P)
      atTop (nhds (ENNReal.ofReal (h 0)))) :
    ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, r ≠ 0 ∧ |r| < ε ∧ a ≤ h r := by
  intro ε hε
  by_contra hn
  push_neg at hn
  let G (n : ℕ) (ω : Ω) := ENNReal.ofReal (h (Z n ω))
  have hupper : ∀ᵐ ω ∂P, limsup (fun n => G n ω) atTop ≤ ENNReal.ofReal a := by
    filter_upwards [hnz, hconv] with ω hω hc
    have hd := tendsto_iff_dist_tendsto_zero.mp hc
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hd.eventually (eventually_lt_nhds hε))
    rw [limsup_eq_iInf_iSup_of_nat]
    apply iInf_le_of_le N
    refine iSup_le fun n => iSup_le fun hNn => ?_
    have hh : |Z n ω| < ε := by simpa [Real.dist_eq] using hN n hNn
    exact ENNReal.ofReal_le_ofReal (hn (Z n ω) (hω n) hh).le
  have hfatou := limsup_lintegral_le (μ := P) (f := G)
    (fun _ => 1) hm
    (fun n => Eventually.of_forall fun ω => ENNReal.ofReal_le_one.mpr (hb (Z n ω)).2)
    (by simp)
  have hbound : (∫⁻ ω, limsup (fun n => G n ω) atTop ∂P) ≤ ENNReal.ofReal a := by
    calc
      _ ≤ ∫⁻ _ : Ω, ENNReal.ofReal a ∂P := lintegral_mono_ae hupper
      _ = _ := by simp
  have hlim : limsup (fun n => ∫⁻ ω, G n ω ∂P) atTop =
      ENNReal.ofReal (h 0) := hmean.limsup_eq
  rw [hlim] at hfatou
  exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (lt_trans ha ha0)).mpr ha0))
    (hfatou.trans hbound)

