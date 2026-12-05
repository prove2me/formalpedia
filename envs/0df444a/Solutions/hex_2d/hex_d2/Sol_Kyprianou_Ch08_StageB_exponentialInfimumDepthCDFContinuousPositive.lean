-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.exponentialInfimumDepthCDFContinuousPositive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:58:28.664057+00:00
-- url     : https://prove2.me/submissions/5b4ca194-2204-4fc6-9811-6a87a6e3fdfb

import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_80.hex_e7.Thm_Kyprianou_Ch08_StageB_source_result81_avram_down_clock_cdf

open Filter MeasureTheory ProbabilityTheory Set AvramDividend.Classical
  Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

/-- The depth below the starting reserve at an independent exponential
    horizon has a continuous CDF at every positive depth. -/
theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    (X : SpectrallyNegativeLevy P F) (D : SpectrallyNegativeModel Ω P)
    (hEq : ∀ᵐ w ∂P, ∀ t, X.X t w = D.X t w)
    (q : ℝ) (hq : 0 < q) :
    ContinuousOn (cdf ((P.prod (expMeasure q)).map
      (fun z : Ω × ℝ => -sInf {y : ℝ | ∃ s : ℝ≥0,
        s ≤ z.2.toNNReal ∧ y = X.X s z.1}))) (Ioi (0 : ℝ)) := by
  classical
  obtain ⟨ψ, W, _, hW, hDown, _⟩ := source_result8_1_v2 Ω P D
  let ρ := (P.prod (expMeasure q)).map (fun z : Ω × ℝ =>
    -sInf {y : ℝ | ∃ s : ℝ≥0, s ≤ z.2.toNNReal ∧ y = X.X s z.1})
  have hformula (x : ℝ) :
      cdf ρ x = 1 - (Zscale q (W q) x - q / Phi ψ q * W q x) := by
    have hsame : downExpectation P X.X q x = downExpectation P D.X q x := by
      unfold downExpectation
      apply integral_congr_ae
      filter_upwards [hEq] with w hw
      simp only [tauMinus, shifted, hw]
    have h := source_result81_avram_down_clock_cdf X q hq x
    change downExpectation P X.X q x = 1 - cdf ρ x at h
    rw [hsame, hDown q x hq] at h
    linarith
  have hWc : ContinuousOn (W q) (Ici (0 : ℝ)) := (hW q hq.le).2.2.2.1
  have hZc : ContinuousOn (Zscale q (W q)) (Ioi (0 : ℝ)) := by
    intro x hx
    have hx0 : 0 < x := hx
    let b := x+1
    have h0b : 0 ≤ b := by dsimp [b]; linarith
    have hb : x < b := by dsimp [b]; linarith
    have hWcb : ContinuousOn (W q) (uIcc (0 : ℝ) b) := by
      rw [uIcc_of_le h0b]
      exact hWc.mono Icc_subset_Ici_self
    have hWint : IntegrableOn (W q) (uIcc (0 : ℝ) b) volume :=
      hWcb.integrableOn_uIcc
    have hInt : ContinuousOn (fun u : ℝ => ∫ y in (0 : ℝ)..u, W q y)
        (uIcc (0 : ℝ) b) := intervalIntegral.continuousOn_primitive_interval hWint
    have hZI : ContinuousOn (Zscale q (W q)) (uIcc (0 : ℝ) b) :=
      continuousOn_const.add (continuousOn_const.mul hInt)
    have hnb : uIcc (0 : ℝ) b ∈ 𝓝 x := by
      rw [uIcc_of_le h0b]
      exact Icc_mem_nhds hx0 hb
    have hxI : x ∈ uIcc (0 : ℝ) b := mem_of_mem_nhds hnb
    exact ((hZI x hxI).continuousAt hnb).continuousWithinAt
  have hF : ContinuousOn (fun x =>
      1 - (Zscale q (W q) x - q / Phi ψ q * W q x)) (Ioi (0 : ℝ)) :=
    continuousOn_const.sub (hZc.sub (continuousOn_const.mul (hWc.mono Ioi_subset_Ici_self)))
  exact hF.congr fun x _ => hformula x
