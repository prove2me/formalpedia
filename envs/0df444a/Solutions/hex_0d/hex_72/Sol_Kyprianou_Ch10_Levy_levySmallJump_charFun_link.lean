-- Prove2me | solution 1 for Kyprianou.Ch10.Levy.levySmallJump_charFun_link
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T07:20:12.210166+00:00
-- url     : https://prove2.me/submissions/4746d870-96fc-4e74-ad0b-ebcc394ca76e

import Definitions.hex_58.hex_fa.Def_LeanLevy_Levy_CompensatedIntegral
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Definitions.hex_1b.hex_6e.Def_LeanLevy_Probability_Poisson
import Definitions.hex_5b.hex_2a.Def_LeanLevy_RandomMeasure_PoissonCompensated
import Definitions.hex_68.hex_0e.Def_LeanLevy_RandomMeasure_PoissonPointFamily
import Definitions.hex_ed.hex_50.Def_LeanLevy_RandomMeasure_PoissonRandomMeasure
import Definitions.hex_75.hex_45.Def_LeanLevy_RandomMeasure_TimeSpacePoisson
import Theorems.hex_c7.hex_11.Thm_ProbabilityTheory_charFun_map_smallJumpBandIntegral
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] {Ω₀ : Type} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [SigmaFinite ν]
    (hν : ProbabilityTheory.IsLevyMeasure ν)
    {K : ℕ → Ω → ℕ} {X : ℕ → ℕ → Ω → ℝ × ℝ}
    (hd : ProbabilityTheory.IsPoissonPointFamily K X ((volume : Measure ℝ).prod ν) μ)
    {Xsmall : ℝ≥0 → Ω₀ → ℝ}
    (hchar : ∀ (t : ℝ≥0) (ξ : ℝ),
      charFun (P.map (Xsmall t)) ξ =
        Complex.exp ((((t : ℝ) : ℂ)) *
          ∫ x in Set.Ioo (-1 : ℝ) 1,
            ProbabilityTheory.levyCompensatedIntegrand ξ x ∂ν)) :
    ∀ (t : ℝ≥0) (ξ : ℝ),
      charFun (P.map (Xsmall t)) ξ =
        charFun (μ.map ⇑(ProbabilityTheory.levyCompensatedSmallJump hd hν (t : ℝ))) ξ ∧
      charFun (μ.map ⇑(ProbabilityTheory.levyCompensatedSmallJump hd hν (t : ℝ))) ξ =
        Complex.exp ((((t : ℝ) : ℂ)) *
          ∫ x in Set.Ioo (-1 : ℝ) 1,
            ProbabilityTheory.levyCompensatedIntegrand ξ x ∂ν) := by
  intro t ξ
  -- The banked small-jump band charFun identity, at s = 0: the compensated
  -- Poisson integral of the band test function on (0, t] x (-1, 1) has
  -- charFun exp (t * int_{(-1,1)} (e^{ix xi} - 1 - ix xi) dnu).
  have hband := ProbabilityTheory.charFun_map_smallJumpBandIntegral hd hν
    (s := (0 : ℝ)) (t := (t : ℝ)) (by positivity) ξ
  -- On (-1, 1) the compensator indicator in levyCompensatedIntegrand is 1,
  -- so its set integral is the band theorem's explicit integrand.
  have hint : (∫ x in Set.Ioo (-1 : ℝ) 1,
        (Complex.exp (↑x * ↑ξ * Complex.I) - 1 - ↑x * ↑ξ * Complex.I) ∂ν)
      = ∫ x in Set.Ioo (-1 : ℝ) 1,
          ProbabilityTheory.levyCompensatedIntegrand ξ x ∂ν := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    have habs : |x| < 1 := abs_lt.mpr ⟨hx1, hx2⟩
    unfold ProbabilityTheory.levyCompensatedIntegrand
    rw [if_pos habs, mul_one]
  -- levyCompensatedSmallJump at time t is exactly the band integral at s = 0:
  -- memLp_two_smallJumpFun is defined as memLp_two_smallJumpBandFun at 0.
  have hfun : (fun ω => (compensatedPoissonIntegral hd
        ((memLp_two_smallJumpBandFun hν (0 : ℝ) (t : ℝ)).toLp
          ((Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ Set.Ioo (-1 : ℝ) 1).indicator fun p => p.2))) ω)
      = ⇑(ProbabilityTheory.levyCompensatedSmallJump hd hν (t : ℝ)) := by
    rfl
  rw [hfun, hint] at hband
  simp only [sub_zero] at hband
  refine ⟨?_, hband⟩
  rw [hchar t ξ, hband]
