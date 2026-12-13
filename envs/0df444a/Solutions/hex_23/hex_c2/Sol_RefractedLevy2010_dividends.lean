-- Prove2me | solution 1 for RefractedLevy2010.dividends
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:29:26.978714+00:00
-- url     : https://prove2.me/submissions/35c3c45e-c969-4d5e-b0d6-1366fdd9e611
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_65.hex_c5.Thm_RefractedLevy2010_theorem6_down
import Theorems.hex_21.hex_44.Thm_RefractedLevy2010_Bridges_scaleTailReflection
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (r : ℝ) (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r)
    (hx : 0 ≤ x) (hb : 0 ≤ b) :
    ENNReal.ofReal δ * occupation P U q (lower U 0) (Ioi b) =
      ENNReal.ofReal (dividendFormula W V q δ b r x) ∧
      0 ≤ dividendFormula W V q δ b r x := by
  have hr' : 0 < r := by
    have H : 0 ≤ r ∧ X.ψ r - δ*r = q := hr.1
    rcases H.1.eq_or_lt with heq | hpos
    · have hz : X.ψ 0 = 0 := by simp [SpectrallyNegativeLevy.ψ, laplaceExponent]
      have := H.2
      rw [← heq, hz, mul_zero, sub_zero] at this
      linarith
    · exact hpos
  obtain ⟨_,hnn,hden⟩ := RefractedLevy2010.theorem6_down X hcomplete
    δ hδ b x U hU q hq W V hW hV r hr hx hb
  obtain ⟨hVint,hVidentity⟩ := RefractedLevy2010.Bridges.scaleTailReflection V hV.1 hV.2.2.1 x b
  let A : ℝ := w W V δ b x 0 / tailLaplace (deriv W) r b / δ
  let f : ℝ → ℝ := fun y => A * Real.exp (-r*y) - V (x-y)
  have hAexp : IntegrableOn (fun y : ℝ => Real.exp (-r*y)) (Ioi b) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos hr') b
  have hf : IntegrableOn f (Ioi b) := (hAexp.const_mul A).sub hVint
  have hfEq : EqOn (downDensity W V δ b r x) f (Ioi b) := by
    intro y hy'
    have hy : b < y := mem_Ioi.mp hy'
    simp only [downDensity, kernel, if_pos (hb.trans hy.le), if_pos hy.le, f,A]
    ring
  have hfN : 0 ≤ᵐ[volume.restrict (Ioi b)] f := by
    have hres := ae_mono (Measure.restrict_le_self (s := Ioi b)) hnn
    filter_upwards [hres, ae_restrict_mem measurableSet_Ioi (μ := volume)] with y hy hm
    rw [← hfEq hm]
    exact hy
  have hI : (∫ y in Ioi b, f y) = A * (Real.exp (-r*b) / r) - ∫ y in (0 : ℝ)..(x-b), V y := by
    dsimp [f]
    rw [integral_sub (hAexp.const_mul A) hVint, integral_const_mul,
      integral_exp_mul_Ioi (neg_neg_of_pos hr') b, hVidentity]
    simp [div_eq_mul_inv]
  have hformula : δ * (∫ y in Ioi b, f y) = dividendFormula W V q δ b r x := by
    rw [hI]
    dsimp [A, dividendFormula, Z]
    have he := Real.exp_neg (r*b)
    rw [neg_mul, he]
    by_cases ht : tailLaplace (deriv W) r b = 0
    · simp only [ht, div_zero, zero_div, zero_mul, mul_zero, sub_zero, add_zero]
      field_simp [hq.ne']
      <;> ring
    · field_simp [hδ.1.ne',hr'.ne',hq.ne',ht,Real.exp_ne_zero]
      <;> ring
  refine ⟨?_, ?_⟩
  · rw [hden (Ioi b) measurableSet_Ioi]
    have heq : (∫⁻ y in Ioi b, ENNReal.ofReal (downDensity W V δ b r x y)) =
        ∫⁻ y in Ioi b, ENNReal.ofReal (f y) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with y hy
      rw [hfEq hy]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hf hfN,
      ← ENNReal.ofReal_mul hδ.1.le, hformula]
  · rw [← hformula]
    exact mul_nonneg hδ.1.le (integral_nonneg_of_ae hfN)
