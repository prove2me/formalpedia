-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.equal_real_negative_laplace_transforms_agree_on_negative_complex_half_plane
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:27:03.579183+00:00
-- url     : https://prove2.me/submissions/a9adaab0-8a15-4d05-a9db-7dd4be29fa63

import Mathlib.Probability.Moments.ComplexMGF

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
set_option autoImplicit false

theorem solution (μ ν : Measure ℝ)
    (hμ : ∀ t < (0:ℝ), Integrable (fun x : ℝ => Real.exp (t*x)) μ)
    (hν : ∀ t < (0:ℝ), Integrable (fun x : ℝ => Real.exp (t*x)) ν)
    (heq : ∀ t < (0:ℝ), (∫ x, Real.exp (t*x) ∂μ) = ∫ x, Real.exp (t*x) ∂ν) :
    EqOn (complexMGF id μ) (complexMGF id ν) {z : ℂ | z.re < 0} := by
  let S : Set ℂ := Complex.reLm ⁻¹' (Iio (0:ℝ))
  have interiorExp (ρ : Measure ℝ)
      (hρ : ∀ t < (0:ℝ), Integrable (fun x : ℝ => Real.exp (t*x)) ρ) :
      Iio (0:ℝ) ⊆ interior (integrableExpSet id ρ) :=
    interior_maximal (fun t ht => hρ t ht) isOpen_Iio
  have anal (ρ : Measure ℝ)
      (hρ : ∀ t < (0:ℝ), Integrable (fun x : ℝ => Real.exp (t*x)) ρ) :
      AnalyticOnNhd ℂ (complexMGF id ρ) S :=
    analyticOnNhd_complexMGF.mono (fun _ hz => interiorExp ρ hρ hz)
  have hc : Convex ℝ S := (convex_Iio (0:ℝ)).linear_preimage Complex.reLm
  have hpt : ((-1 : ℝ) : ℂ) ∈ S := by norm_num [S, Set.mem_preimage, Complex.reLm]
  have hfr : ∃ᶠ (t : ℝ) in 𝓝[≠] (-1), complexMGF id μ t = complexMGF id ν t := by
    have hh : ∀ᶠ (t : ℝ) in 𝓝[≠] (-1), t < 0 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Iio_mem_nhds (show (-1:ℝ) < 0 by norm_num))
    exact (hh.mono (fun t ht => by
      simpa only [complexMGF_ofReal, mgf, id_eq] using
        congrArg (fun y : ℝ => (y : ℂ)) (heq t ht))).frequently
  have hz : ∃ᶠ z in 𝓝[≠] (((-1:ℝ) : ℂ)), complexMGF id μ z = complexMGF id ν z := by
    rw [frequently_iff_seq_forall] at hfr ⊢
    obtain ⟨xs,hlim,hxs⟩ := hfr
    refine ⟨fun n => (xs n : ℂ), ?_, hxs⟩
    rw [tendsto_nhdsWithin_iff] at hlim ⊢
    refine ⟨Filter.tendsto_ofReal_iff.mpr hlim.1, ?_⟩
    apply hlim.2.mono
    intro n hn he
    change xs n ≠ (-1 : ℝ) at hn
    change ((xs n : ℝ) : ℂ) = ((-1 : ℝ) : ℂ) at he
    exact hn (Complex.ofReal_injective he)
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (anal μ hμ) (anal ν hν) hc.isPreconnected hpt hz
