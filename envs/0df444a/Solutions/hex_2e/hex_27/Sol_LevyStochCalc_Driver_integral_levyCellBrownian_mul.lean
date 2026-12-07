-- Prove2me | solution 1 for LevyStochCalc.Driver.integral_levyCellBrownian_mul
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:09:56.333386+00:00
-- url     : https://prove2.me/submissions/83672a7a-d516-44f9-8b6c-8a6ab0056757

import Definitions.hex_7a.hex_c7.Def_LevyStochCalc_Driver_CellBrownianStep_F000
import Theorems.hex_a4.hex_60.Thm_LevyStochCalc_Driver_LevyDriver_integral_increment_mul_increment
open private integral_increment_sq_sub_mul levyCellBrownian_of_ne levyCellBrownian_self measurable_levyCellBrownian_restSigma from Definitions.hex_7a.hex_c7.Def_LevyStochCalc_Driver_CellBrownianStep_F000
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
namespace LevyStochCalc.Driver
set_option backward.isDefEq.respectTransparency false
universe u v w
variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d q : ℕ}
theorem _root_.solution (D : LevyDriver.{u, v, w} P d ν) (a b a' b' : Fin d)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ ω, levyCellBrownian D s t a b ω * levyCellBrownian D s t a' b' ω ∂P
      = (t - s) ^ 2 * ((if a = a' then 1 else 0) * (if b = b' then 1 else 0)
        + (if a = b' then 1 else 0) * (if b = a' then 1 else 0)) := by
  by_cases hab : a = b
  · subst hab
    by_cases hab' : a' = b'
    · subst hab'
      by_cases haa : a = a'
      · subst haa
        simp only [levyCellBrownian_self, if_true]
        rw [integral_increment_sq_sub_mul D a hs hst]
        ring
      · have hZ : Measurable[Brownian.sigmaBrownian (D.W.W a)] (levyCellBrownian D s t a a) :=
          ((Measurable.of_comap_le (Brownian.comap_increment_le_sigmaBrownian (D.W.W a) s t)).mul
            (Measurable.of_comap_le (Brownian.comap_increment_le_sigmaBrownian (D.W.W a) s t))).sub
            measurable_const
        rw [D.integral_mul_eq_mul_integral_of_restSigma a hZ
          (measurable_levyCellBrownian_restSigma D s t (Ne.symm haa) (Ne.symm haa)),
          integral_levyCellBrownian D a a hs hst, zero_mul]
        simp [haa]
    · by_cases haa : a = a'
      · subst haa
        refine (integral_congr_ae (Eventually.of_forall fun ω => ?_)).trans
          ((D.integral_increment_mul_eq_zero_of_restSigma b' hs hst
            (Y := fun ω => levyCellBrownian D s t a a ω * ((D.W.W a).W t ω - (D.W.W a).W s ω))
            ((measurable_levyCellBrownian_restSigma D s t hab' hab').mul
              (D.measurable_increment_restSigma hab' s t))).trans ?_)
        · simp only [levyCellBrownian_of_ne D s t hab' ω]
          ring
        · simp [hab']
      · refine (integral_congr_ae (Eventually.of_forall fun ω => ?_)).trans
          ((D.integral_increment_mul_eq_zero_of_restSigma a' hs hst
            (Y := fun ω => levyCellBrownian D s t a a ω * ((D.W.W b').W t ω - (D.W.W b').W s ω))
            ((measurable_levyCellBrownian_restSigma D s t haa haa).mul
              (D.measurable_increment_restSigma (Ne.symm hab') s t))).trans ?_)
        · simp only [levyCellBrownian_of_ne D s t hab' ω]
          ring
        · simp [haa]
  · by_cases h1 : a ≠ a' ∧ a ≠ b'
    · refine (integral_congr_ae (Eventually.of_forall fun ω => ?_)).trans
        ((D.integral_increment_mul_eq_zero_of_restSigma a hs hst
          (Y := fun ω => ((D.W.W b).W t ω - (D.W.W b).W s ω) * levyCellBrownian D s t a' b' ω)
          ((D.measurable_increment_restSigma (Ne.symm hab) s t).mul
            (measurable_levyCellBrownian_restSigma D s t (Ne.symm h1.1) (Ne.symm h1.2)))).trans
          ?_)
      · simp only [levyCellBrownian_of_ne D s t hab ω]
        ring
      · simp [h1.1, h1.2]
    by_cases h2 : b ≠ a' ∧ b ≠ b'
    · refine (integral_congr_ae (Eventually.of_forall fun ω => ?_)).trans
        ((D.integral_increment_mul_eq_zero_of_restSigma b hs hst
          (Y := fun ω => ((D.W.W a).W t ω - (D.W.W a).W s ω) * levyCellBrownian D s t a' b' ω)
          ((D.measurable_increment_restSigma hab s t).mul
            (measurable_levyCellBrownian_restSigma D s t (Ne.symm h2.1) (Ne.symm h2.2)))).trans
          ?_)
      · simp only [levyCellBrownian_of_ne D s t hab ω]
        ring
      · simp [h2.1, h2.2]
    have hsq : ∫ ω, ((D.W.W a).W t ω - (D.W.W a).W s ω) * ((D.W.W b).W t ω - (D.W.W b).W s ω)
        * (((D.W.W a).W t ω - (D.W.W a).W s ω) * ((D.W.W b).W t ω - (D.W.W b).W s ω)) ∂P
        = (t - s) ^ 2 := by
      have hZ : Measurable[Brownian.sigmaBrownian (D.W.W a)]
          fun ω => (D.W.W a).W t ω - (D.W.W a).W s ω :=
        Measurable.of_comap_le (Brownian.comap_increment_le_sigmaBrownian (D.W.W a) s t)
      refine (integral_congr_ae (Eventually.of_forall fun ω => ?_)).trans
        ((D.integral_mul_eq_mul_integral_of_restSigma a (hZ.mul hZ)
          ((D.measurable_increment_restSigma (Ne.symm hab) s t).mul
            (D.measurable_increment_restSigma (Ne.symm hab) s t))).trans ?_)
      · simp only [Pi.mul_apply]
        ring
      · simp only [Pi.mul_apply]
        rw [D.integral_increment_mul_increment a a hs hst,
          D.integral_increment_mul_increment b b hs hst, if_pos rfl, if_pos rfl]
        ring
    by_cases haa : a = a'
    · subst haa
      have hbb : b = b' := by
        by_contra hbb
        exact h2 ⟨hab ∘ Eq.symm, hbb⟩
      subst hbb
      refine (integral_congr_ae (Eventually.of_forall fun ω => ?_)).trans (hsq.trans ?_)
      · simp only [levyCellBrownian_of_ne D s t hab]
      · simp [hab, Ne.symm hab]
    · have hab'' : a = b' := by
        by_contra h
        exact h1 ⟨haa, h⟩
      subst hab''
      have hba : b = a' := by
        by_contra h
        exact h2 ⟨h, Ne.symm hab⟩
      subst hba
      refine (integral_congr_ae (Eventually.of_forall fun ω => ?_)).trans (hsq.trans ?_)
      · simp only [levyCellBrownian_of_ne D s t hab, levyCellBrownian_of_ne D s t (Ne.symm hab)]
        ring
      · simp [hab, Ne.symm hab]
end LevyStochCalc.Driver
