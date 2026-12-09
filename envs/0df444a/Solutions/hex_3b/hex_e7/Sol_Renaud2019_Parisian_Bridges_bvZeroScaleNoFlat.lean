-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.bvZeroScaleNoFlat
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:16:32.182192+00:00
-- url     : https://prove2.me/submissions/abe630ff-7f0d-4146-9b4c-1f04932ff21b

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_8e.hex_02.Thm_Renaud2019_Parisian_Bridges_bvVolterraAllDiscounts
import Theorems.hex_6b.hex_f4.Thm_Renaud2019_Parisian_Bridges_noFlatOfGapVolterra
import Theorems.hex_96.hex_eb.Thm_Noba2018_Periodic_Bridges_boundedActualOrigin
import Theorems.hex_fe.hex_d1.Thm_AvramDividend_Classical_chat07_bv_negative_jump_min_abs_integrable
import Mathlib.Tactic

open MeasureTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Interval
noncomputable section
set_option autoImplicit false

/-- For nonmonotone bounded-variation risk processes, the exact zero-scale
function has no constant right tail, also with atoms and infinite activity. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (W : ℝ → ℝ) (hW : IsScaleFunction L 0 W) (hBV : L.BoundedVariation)
    (hLarge : ∃ t : ℝ, 0 ≤ t ∧ ∀ s ≥ t, 0 < L.ψ s) :
    ∀ x ≥ 0, ∃ t, x < t ∧ W x < W t := by
  have hd : 0 < L.drift := lt_of_not_ge (fun h => hL.1 ⟨hBV,Or.inl h⟩)
  have hνn : L.ν ≠ 0 := fun h => hL.1 ⟨hBV,Or.inr h⟩
  have h0 := Bridges.boundedActualOrigin L hL 0 W hW hBV
  have hmon : Monotone W := by
    intro a b hab
    by_cases ha : 0 ≤ a
    · exact hW.2.2.2.1 ha (ha.trans hab) hab
    · rw [hW.1 a (lt_of_not_ge ha)]
      by_cases hb : 0 ≤ b
      · exact hW.2.1 b hb
      · rw [hW.1 b (lt_of_not_ge hb)]
  have hCut (a : ℝ) (ha : a < 0) : L.ν (Iio a) < ⊤ := by
    let m := min (1 : ℝ) (-a)
    have hm : 0 < m := lt_min (by norm_num) (neg_pos.mpr ha)
    have hI := chat07_bv_negative_jump_min_abs_integrable L hBV
    have H := hI.measure_ge_lt_top hm
    have hR : (L.ν.restrict (Iio (0 : ℝ))) (Iio a) = L.ν (Iio a) := by
      rw [Measure.restrict_apply measurableSet_Iio,inter_eq_left.mpr (Iio_subset_Iio ha.le)]
    rw [←hR]
    refine lt_of_le_of_lt (measure_mono ?_) H
    intro y hy
    have hy' : y < a := hy
    change m ≤ min 1 |y|
    exact le_min (min_le_left _ _) ((min_le_right _ _).trans (by rw [abs_of_neg (hy'.trans ha)]; linarith))
  have hNonzero : ∃ ε > 0, 0 < L.ν (Iio (-ε)) := by
    by_contra! hNo
    have hu : (⋃ n : ℕ, Iio (-(1/(n+1 : ℝ)))) = Iio 0 := by
      ext y
      simp only [mem_iUnion,mem_Iio]
      constructor
      · rintro ⟨n,hn⟩
        exact hn.trans_le (neg_nonpos.mpr (by positivity))
      · intro hy
        obtain ⟨n,hn⟩ := exists_nat_one_div_lt (neg_pos.mpr hy)
        exact ⟨n,by linarith⟩
    have hNull : L.ν (Iio (0:ℝ)) = 0 := by
      rw [←hu,measure_iUnion_null_iff]
      intro n
      exact le_antisymm (hNo _ (by positivity)) bot_le
    have hνU : L.ν univ = 0 := by
      rw [← Iio_union_Ici (a:=(0:ℝ)), measure_union (Iio_disjoint_Ici le_rfl) measurableSet_Ici,
        hNull,L.ν_Ici,add_zero]
    exact hνn (Measure.measure_univ_eq_zero.mp hνU)
  obtain ⟨hJI,hV⟩ := Renaud2019.Parisian.Bridges.bvVolterraAllDiscounts L hL 0 hLarge W hW hBV
  refine Renaud2019.Parisian.Bridges.noFlatOfGapVolterra W L.ν L.drift hmon hW.2.2.1
    hW.1 (by rw [h0]; positivity) hCut hNonzero (by simpa only [zero_mul,zero_add] using hJI) ?_
  intro t ht
  rcases ht.eq_or_lt with he | hp
  · rw [←he,h0,mul_one_div_cancel hd.ne',intervalIntegral.integral_same,add_zero]
  · simpa only [zero_mul,zero_add] using hV t hp
