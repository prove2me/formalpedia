-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_gaussian_positive_stieltjes_left_grid_L1_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T09:13:32.989141+00:00
-- url     : https://prove2.me/submissions/9be3ba50-0a45-4ee5-ba4a-671ad1f9de11

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Function.L2Space
import Theorems.hex_6e.hex_cd.Thm_AvramDividend_Classical_uniformIntegrable_one_of_uniform_l2_seminorm_bound
import Theorems.hex_f5.hex_52.Thm_AvramDividend_Classical_avram_a07_gaussian_positive_stieltjes_left_grid_uniform_L2
import Theorems.hex_b9.hex_90.Thm_AvramDividend_Classical_avram_a07_gaussian_positive_stieltjes_left_grid_probability_limit
open MeasureTheory Filter Set AvramDividend.Classical
open scoped ENNReal NNReal Topology
/-- Uniform second moments upgrade convergence in probability to L1. -/
private theorem a07_vitali {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (S : ℕ → Ω → ℝ) (R : Ω → ℝ)
    (hLp : ∀ j, MemLp (S j) 2 P)
    (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ j, (∫ ω, (S j ω)^2 ∂P) ≤ K)
    (hconv : TendstoInMeasure P S atTop R) :
    Tendsto (fun j => ∫⁻ ω, ‖S j ω - R ω‖ₑ ∂P) atTop (𝓝 0) := by
  let B : ℝ≥0 := NNReal.mk (K ^ (1 / 2 : ℝ)) (Real.rpow_nonneg hK _)
  have hL2 (j : ℕ) : eLpNorm (S j) 2 P ≤ (B : ENNReal) := by
    have hf := (hLp j).eLpNorm_eq_integral_rpow_norm
      (show (2 : ENNReal) ≠ 0 by norm_num)
      (show (2 : ENNReal) ≠ ⊤ by norm_num)
    have hsq : (fun ω => ‖S j ω‖ ^ ((2 : ENNReal).toReal)) =
        (fun ω => (S j ω)^2) := by
      funext ω
      simp [Real.norm_eq_abs, Real.rpow_natCast, sq_abs]
    rw [hsq] at hf
    have hf' : eLpNorm (S j) 2 P =
        ENNReal.ofReal ((∫ ω, (S j ω)^2 ∂P) ^ (1 / 2 : ℝ)) := by
      simpa [one_div] using hf
    rw [hf']
    exact (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (integral_nonneg fun ω => sq_nonneg (S j ω))
        (hbound j) (by norm_num))).trans_eq
      (ENNReal.ofReal_eq_coe_nnreal (Real.rpow_nonneg hK (1 / 2 : ℝ)))
  have hUI := uniformIntegrable_one_of_uniform_l2_seminorm_bound
    P S B (fun j => (hLp j).aestronglyMeasurable) hL2
  have hR := hUI.memLp_of_tendstoInMeasure hconv
  have hL1 := tendsto_Lp_finite_of_tendstoInMeasure
    (p := (1 : ENNReal)) (by norm_num) (by norm_num)
    (fun j => (hLp j).aestronglyMeasurable) hR hUI.2.1 hconv
  simpa only [eLpNorm_one_eq_lintegral_enorm, Pi.sub_apply] using hL1

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hν : X.ν = 0)
    (q : ℝ) (v : ℝ → ℝ) (a b l u : ℝ) (hal : a < l) (hub : u < b)
    (hv : ContDiffOn ℝ 2 v (Ioo a b))
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ρ : Ω → ℝ≥0) (T : ℝ≥0)
    (hStop : IsStoppingTime 𝓕.rightCont (fun ω => (ρ ω : WithTop ℝ≥0)))
    (hBound : ∀ ω, ρ ω ≤ T)
    (hInitial : ∀ ω, x - rightLimit D 0 ω ∈ Icc l u)
    (hActive : ∀ ω t, 0 < t → t < ρ ω →
      riskProcess X x D t ω ∈ Icc l u ∧
      (riskProcess X x D t ω - (rightLimit D t ω - D t ω)) ∈ Icc l u)
    (hTerminal : ∀ᵐ ω ∂P, 0 < ρ ω → riskProcess X x D (ρ ω) ω ∈ Icc l u) :
  let pre : ℝ≥0 → Ω → ℝ := riskProcess X x D
  let jump : ℝ≥0 → Ω → ℝ := fun t ω => rightLimit D t ω - D t ω
  let post : ℝ≥0 → Ω → ℝ := fun t ω => pre t ω - jump t ω
  let toll : Ω → ℝ → ℝ := fun ω s =>
    if jump s.toNNReal ω = 0 then deriv v (pre s.toNNReal ω)
    else (v (pre s.toNNReal ω) - v (post s.toNNReal ω)) / jump s.toNNReal ω
  let paid : Ω → ℝ → ℝ := fun ω s => Real.exp (-(q * s)) * toll ω s
  let finish : Ω → ℝ := fun ω =>
    if ρ ω = 0 then post (ρ ω) ω else pre (ρ ω) ω
  let driftTerm : Ω → ℝ → ℝ := fun ω s =>
    Real.exp (-(q * s)) * (X.generator v (pre s.toNNReal ω) - q * v (pre s.toNNReal ω))
  let clamp : ℝ → ℝ := fun y => max l (min u y)
  let R : ℝ≥0 → Ω → ℝ := fun t ω => X.X t ω - (t : ℝ) * X.c
  let step : ℕ → ℝ≥0 := fun j => T / ((j + 1 : ℕ) : ℝ≥0)
  let left : ℕ → ℕ → ℝ≥0 := fun j i => (i : ℝ≥0) * step j
  let weight : ℕ → ℕ → Ω → ℝ := fun j i ω =>
    if ρ ω ≤ left j i then 0 else
      Real.exp (-(q * (left j i : ℝ))) * deriv v (clamp (post (left j i) ω))
  let S : ℕ → Ω → ℝ := fun j ω => ∑ i ∈ Finset.range (j + 1),
    weight j i ω * (R (left j i + step j) ω - R (left j i) ω)
  let residual : Ω → ℝ := fun ω =>
    (Real.exp (-(q * (ρ ω : ℝ))) * v (finish ω) +
      (∫ s in Ioo (0 : ℝ) (ρ ω : ℝ), paid ω s ∂(dividendMeasure D ω))) -
        v (post 0 ω) - (∫ s in Ico (0 : ℝ) (ρ ω : ℝ), driftTerm ω s)
  Tendsto (fun j => ∫⁻ ω, ‖S j ω - residual ω‖ₑ ∂P) atTop (𝓝 0) := by 
  intro pre jump post toll paid finish driftTerm clamp R step left weight S residual
  letI : IsProbabilityMeasure P := X.isProbability
  obtain ⟨K, hK, hL2⟩ :=
    avram_a07_gaussian_positive_stieltjes_left_grid_uniform_L2
      X hX hBV hν q v a b l u hal hub hv x D hD ρ T hStop hBound hInitial hActive hTerminal
  have hprob := avram_a07_gaussian_positive_stieltjes_left_grid_probability_limit
    X hX hBV hν q v a b l u hal hub hv x D hD ρ T hStop hBound hInitial hActive hTerminal
  exact a07_vitali P S residual (fun j => (hL2 j).1) K hK
    (fun j => (hL2 j).2.2) hprob
