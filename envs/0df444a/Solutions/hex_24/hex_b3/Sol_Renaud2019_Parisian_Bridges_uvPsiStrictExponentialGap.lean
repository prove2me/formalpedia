-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.uvPsiStrictExponentialGap
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:55:28.346708+00:00
-- url     : https://prove2.me/submissions/bc08aeb2-96ae-4c97-8d10-e06e92aaaa09

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_78.hex_50.Thm_AvramDividend_Classical_exp_compensated_jump_integrable_levy
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- The gap between the second and twice the first Laplace exponent is
strictly positive for an unbounded-variation model. The compensators cancel
before integration, leaving the Gaussian variance and a nonnegative jump
square. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hBV : ¬ L.BoundedVariation) : 2*L.ψ 1 < L.ψ 2 := by
  let ν := L.ν.restrict (Iio (0 : ℝ))
  let F (θ y : ℝ) := Real.exp (θ*y)-1-θ*y*(Ioo (-1 : ℝ) 1).indicator 1 y
  let G (y : ℝ) := (Real.exp y-1)^2
  have hI (θ : ℝ) (hθ : 0 ≤ θ) : Integrable (F θ) ν := exp_compensated_jump_integrable_levy L θ hθ
  have hG (y : ℝ) : G y = F 2 y-2*F 1 y := by
    dsimp [G,F]
    rw [one_mul,show 2*y=y+y by ring,Real.exp_add]
    ring
  have hi : Integrable G ν :=
    ((hI 2 (by norm_num)).sub ((hI 1 (by norm_num)).const_mul 2)).congr
      (ae_of_all _ fun y => (hG y).symm)
  have he : L.ψ 2-2*L.ψ 1 = L.σ^2+∫ y, G y ∂ν := by
    change (L.c*2+L.σ^2*2^2/2+(∫ y, F 2 y ∂ν))-
      2*(L.c*1+L.σ^2*1^2/2+(∫ y, F 1 y ∂ν)) = _
    simp_rw [hG]
    rw [integral_sub (hI 2 (by norm_num)) ((hI 1 (by norm_num)).const_mul 2),integral_const_mul]
    ring
  apply sub_pos.mp
  rw [he]
  by_cases hs : 0 < L.σ
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hs) (integral_nonneg (fun _ => sq_nonneg _))
  have hσ : L.σ = 0 := le_antisymm (le_of_not_gt hs) L.σ_nonneg
  have hn : L.ν ≠ 0 := by
    intro hν
    apply hBV
    refine ⟨hσ,?_⟩
    rw [hν,Measure.restrict_zero,lintegral_zero_measure]
    exact ENNReal.zero_lt_top
  have hνpos : 0 < L.ν (Iio (0 : ℝ)) := by
    by_contra! hNull
    apply hn
    apply Measure.measure_univ_eq_zero.mp
    rw [←Iio_union_Ici (a:=(0 : ℝ)),measure_union (Iio_disjoint_Ici le_rfl) measurableSet_Ici,
      L.ν_Ici,add_zero]
    exact le_antisymm hNull bot_le
  have hS : Iio (0 : ℝ) ⊆ Function.support G := by
    intro y hy
    apply ne_of_gt
    unfold G
    apply sq_pos_of_ne_zero
    exact sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr hy).ne
  have hSG : 0 < ν (Function.support G) := by
    apply lt_of_lt_of_le _ (measure_mono hS)
    simpa [ν,Measure.restrict_apply,measurableSet_Iio] using hνpos
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) ((integral_pos_iff_support_of_nonneg
    (fun _ => sq_nonneg _) hi).2 hSG)
