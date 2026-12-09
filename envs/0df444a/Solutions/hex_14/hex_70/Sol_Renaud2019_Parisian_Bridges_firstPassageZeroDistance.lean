-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.firstPassageZeroDistance
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:59:02.950434+00:00
-- url     : https://prove2.me/submissions/e5f15877-d75c-4e0d-9118-d8a8fe2d87b6

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_50.hex_60.Thm_AvramDividend_Classical_twoSidedExitUpTime_mono_threshold

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (r θ : ℝ) (hr : 0 ≤ r)
    (hpass : ∀ b : ℝ, 0 < b →
      (∫⁻ ω, finiteDiscount r (firstUp L 0 b ω) ∂P) =
        ENNReal.ofReal (Real.exp (-θ*b))) :
    ∀ x : ℝ, (∫⁻ ω, finiteDiscount r (firstUp L x x ω) ∂P) = 1 := by
  letI : IsProbabilityMeasure P := L.isProbability
  intro x
  have he : firstUp L x x = firstUp L 0 0 := by
    funext ω
    simp [firstUp]
  rw [he]
  have hanti : Antitone (finiteDiscount r) := by
    intro a b hab
    unfold finiteDiscount
    by_cases hbt : b = ⊤
    · simp [hbt]
    · have hat : a ≠ ⊤ := ne_of_lt (hab.trans_lt (lt_top_iff_ne_top.mpr hbt))
      simp only [if_neg hbt, if_neg hat]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (ENNReal.toReal_mono hbt hab) (neg_nonpos.mpr hr)))
  have hle (b : ℝ) (hb : 0 < b) :
      ENNReal.ofReal (Real.exp (-θ*b)) ≤ (∫⁻ ω, finiteDiscount r (firstUp L 0 0 ω) ∂P) := by
    rw [← hpass b hb]
    apply lintegral_mono
    intro ω
    apply hanti
    simp only [firstUp, le_refl, if_pos, hb.le, sub_zero]
    exact twoSidedExitUpTime_mono_threshold L 0 b hb.le ω
  apply le_antisymm
  · have hb (ω : Ω) : finiteDiscount r (firstUp L 0 0 ω) ≤ 1 := by
      unfold finiteDiscount
      split <;> rename_i hh
      · exact zero_le
      · rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) ENNReal.toReal_nonneg))
    exact (lintegral_mono hb).trans (by simp)
  · have hc : Continuous (fun b : ℝ => ENNReal.ofReal (Real.exp (-θ*b))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have hlim : Tendsto (fun b : ℝ => ENNReal.ofReal (Real.exp (-θ*b)))
        (𝓝[>] 0) (𝓝 1) := by
          have hh := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
          simpa using hh
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact hle b hb
