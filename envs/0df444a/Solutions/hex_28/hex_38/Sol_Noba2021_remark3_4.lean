-- Prove2me | solution 1 for Noba2021.remark3_4
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:47:26.278787+00:00
-- url     : https://prove2.me/submissions/4a80cd75-8802-4dde-b9da-81b333759851

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_49.hex_d2.Thm_Noba2021_Bridges_levyUnitOneSidedInfinite
import Theorems.hex_60.hex_77.Thm_Noba2021_Bridges_discountedCashLowerUnit
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (q : ℝ) (_hq : 0 < q) (a x : ℝ) (ha : Eligible M a) :
    (((∫⁻ z in Iic (-1 : ℝ), ENNReal.ofReal (-z) ∂M.ν) = ⊤ →
        injectionNPV P q (barrier M a x) = ⊤) ∧
      ((∫⁻ z in Ici (1 : ℝ), ENNReal.ofReal z ∂M.ν) = ⊤ →
        dividendNPV P q (barrier M a x) = ⊤)) := by
  let π := barrier M a x
  have hp := (Noba2021.reflection_exists P F M a x ha).1
  have hcase (A : ℝ≥0 → Ω → ℝ) (s c : ℝ)
      (hm : ∀ᵐ ω ∂P, Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω ∧
        ∀ t, ContinuousWithinAt (fun u => A u ω) (Ici t) t)
      (hpath : ∀ᵐ ω ∂P, s*M.X 1 ω ≤ A 1 ω+c)
      (hInf : (∫⁻ ω, ENNReal.ofReal (s*M.X 1 ω) ∂P) = ⊤) :
      (∫⁻ ω, discountedIntegral q (fun t => A t ω) ∂P) = ⊤ := by
    have H : (∫⁻ ω, ENNReal.ofReal (s*M.X 1 ω) ∂P) ≤
        ∫⁻ ω, ENNReal.ofReal (A 1 ω)+ENNReal.ofReal c ∂P := by
      exact lintegral_mono_ae (hpath.mono fun _ hw =>
        (ENNReal.ofReal_le_ofReal hw).trans ENNReal.ofReal_add_le)
    rw [hInf,lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one,
      top_le_iff,ENNReal.add_eq_top] at H
    have hA := H.resolve_right ENNReal.ofReal_ne_top
    have H₂ : (∫⁻ ω, ENNReal.ofReal (Real.exp (-max 0 q))*ENNReal.ofReal (A 1 ω) ∂P) ≤
        ∫⁻ ω, discountedIntegral q (fun t => A t ω) ∂P := by
      exact lintegral_mono_ae (hm.mono fun _ ho =>
        Noba2021.Bridges.discountedCashLowerUnit _ ho.1 ho.2.1 ho.2.2 q)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hA,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'] at H₂
    exact top_le_iff.mp H₂
  constructor
  · intro hm
    have he : (∫⁻ ω, ENNReal.ofReal ((-1:ℝ)*M.X 1 ω) ∂P) = ⊤ := by
      apply Noba2021.Bridges.levyUnitOneSidedInfinite M (Iic (-1)) (-1) measurableSet_Iic
      · intro z hz
        have h : z ≤ (-1:ℝ) := hz
        rw [abs_of_nonpos (by linarith)]
        linarith
      · simpa only [neg_one_mul] using hm
    refine hcase π.R (-1) x ?_ ?_ he
    · filter_upwards [hp.1.2.2] with ω ho
      exact ⟨ho.2.1,ho.2.2.2.1,ho.2.2.2.2.2⟩
    · filter_upwards [hp.1.2.2,hp.2] with ω ho hw
      have h := (hw.1 1).1
      change 0 ≤ x+M.X 1 ω-π.L 1 ω+π.R 1 ω at h
      linarith [ho.2.2.1.trans (ho.1 (show (0:ℝ≥0) ≤ 1 from bot_le))]
  · intro hm
    have he : (∫⁻ ω, ENNReal.ofReal (1*M.X 1 ω) ∂P) = ⊤ := by
      apply Noba2021.Bridges.levyUnitOneSidedInfinite M (Ici 1) 1 measurableSet_Ici
      · intro z hz
        have h : (1:ℝ) ≤ z := hz
        rw [abs_of_nonneg (by linarith)]
        exact h
      · simpa only [one_mul] using hm
    refine hcase π.L 1 (a-x) ?_ ?_ he
    · filter_upwards [hp.1.2.2] with ω ho
      exact ⟨ho.1,ho.2.2.1,ho.2.2.2.2.1⟩
    · filter_upwards [hp.1.2.2,hp.2] with ω ho hw
      have h := (hw.1 1).2
      change x+M.X 1 ω-π.L 1 ω+π.R 1 ω ≤ a at h
      linarith [ho.2.2.2.1.trans (ho.2.1 (show (0:ℝ≥0) ≤ 1 from bot_le))]
