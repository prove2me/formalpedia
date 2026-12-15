-- Prove2me | solution 1 for Noncomputability.Advances.decay_sharp
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:13:38.497104+00:00
-- url     : https://prove2.me/submissions/816b3210-44de-406c-8c32-1ea9babe59c8

import Definitions.hex_4b.hex_4d.Def_NCLimits
import Definitions.hex_07.hex_5b.Def_NCCriterion
import Definitions.hex_aa.hex_8a.Def_NCOverlap
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/- Advances.Decay.EntropyRateSharp -/
section
/-! # The integral exponent at the sharp rank cost -/

noncomputable section
namespace Noncomputability.Advances

/-- The sharp overlap bound of Section VIII. The smaller of the two
registers supplies the local operator alphabet, with identity omitted. -/
theorem decay_sharp (T : Channel) (R v : ℝ) (hR : 0 ≤ R) (hv : 0 < v)
    (hmax : let ζ : ℕ := min T.output T.env ^ 2 - 1
            v ≤ (ζ:ℝ)/(ζ+1))
    (hgap : let ζ : ℕ := min T.output T.env ^ 2 - 1
            R * Real.log 2 + (Real.binEntropy v + v * Real.log ζ) ≤ T.hInf * Real.log 2) :
    Lambda T R ≤ Real.exp (-(∫ x in (0:ℝ)..v, Real.log ((1+x)/(1-x)))) ∧
    Real.exp (-(∫ x in (0:ℝ)..v, Real.log ((1+x)/(1-x)))) ≤ Real.exp (-(v^2)) := by
  let ζ : ℕ := min T.output T.env ^ 2 - 1
  change v ≤ (ζ:ℝ)/(ζ+1) at hmax
  have hz : 0 < ζ := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hmax
    simp at hmax
    exact hv.not_ge hmax
  have hv' := hmax.trans_lt ((div_lt_one (by positivity)).mpr (lt_add_one _))
  refine ⟨?_, Real.exp_le_exp.mpr (neg_le_neg (decay_integral_lower v hv.le hv'))⟩
  by_contra! h
  obtain ⟨b, hb, hb'⟩ := exists_between h
  exact hb'.not_ge (base_le_eventual T R hR ((Real.exp_pos _).trans hb).le
    (Decay.eventual_of_filter T R v b ζ (filter_mass_sharp T R) hR hz hv hmax hgap hb))

end Noncomputability.Advances
end
end

open Noncomputability Noncomputability.Advances

theorem solution : ∀ (T : Channel) (R v : ℝ) (hR : 0 ≤ R) (hv : 0 < v)
    (hmax : let ζ : ℕ := min T.output T.env ^ 2 - 1
            v ≤ (ζ:ℝ)/(ζ+1))
    (hgap : let ζ : ℕ := min T.output T.env ^ 2 - 1
            R * Real.log 2 + (Real.binEntropy v + v * Real.log ζ) ≤ T.hInf * Real.log 2),
    Lambda T R ≤ Real.exp (-(∫ x in (0:ℝ)..v, Real.log ((1+x)/(1-x)))) ∧
    Real.exp (-(∫ x in (0:ℝ)..v, Real.log ((1+x)/(1-x)))) ≤ Real.exp (-(v^2)) :=
  @Noncomputability.Advances.decay_sharp
