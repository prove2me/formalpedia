-- Prove2me | solution 1 for SYK.Probability.second_moment_add_of_indep
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:06:21.662354+00:00
-- url     : https://prove2.me/submissions/1bc6d286-8252-46ce-91b8-8f742bc90efe

module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Definitions.hex_34.hex_03.Def_SYK_Probability_IndependentMoments
section
public section
open MeasureTheory ProbabilityTheory
namespace SYK.Probability
private theorem integrable_pow_le_four {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : MemLp X 4 μ) (k : ℕ) (hk : k ≤ 4) :
    Integrable (fun ω => X ω ^ k) μ := by
  have hn := integrable_norm_pow_of_le hX.aestronglyMeasurable hk
    (hX.integrable_norm_pow (by decide : 4 ≠ 0))
  apply hn.mono' (hX.aestronglyMeasurable.pow k)
  filter_upwards [] with ω
  simp only [Pi.pow_apply, norm_pow, le_refl]
end SYK.Probability
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.Probability
namespace SYK.Probability
theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 4 μ) (hY : MemLp Y 4 μ)
    (hXY : IndepFun X Y μ)
    (hXmean : (∫ ω, X ω ∂μ) = 0)
    (_hYmean : (∫ ω, Y ω ∂μ) = 0) :
    (∫ ω, (X ω + Y ω) ^ 2 ∂μ) =
      (∫ ω, X ω ^ 2 ∂μ) + (∫ ω, Y ω ^ 2 ∂μ) := by
  have hX1 : Integrable X μ := by
    simpa using integrable_pow_le_four hX 1 (by decide)
  have hY1 : Integrable Y μ := by
    simpa using integrable_pow_le_four hY 1 (by decide)
  have hX2 := integrable_pow_le_four hX 2 (by decide)
  have hY2 := integrable_pow_le_four hY 2 (by decide)
  have hXYint : Integrable (fun ω => X ω * Y ω) μ := by
    change Integrable (X * Y) μ
    exact hXY.integrable_mul hX1 hY1
  have eXY : (∫ ω, X ω * Y ω ∂μ) = 0 := by
    have h := hXY.integral_mul_eq_mul_integral
      hX1.aestronglyMeasurable hY1.aestronglyMeasurable
    simpa only [Pi.mul_apply, hXmean, zero_mul] using h
  have hp (ω : Ω) : (X ω + Y ω) ^ 2 =
      X ω ^ 2 + 2 * (X ω * Y ω) + Y ω ^ 2 := by ring
  have hB := hXYint.const_mul 2
  have hAB := hX2.add hB
  calc
    (∫ ω, (X ω + Y ω) ^ 2 ∂μ) =
        ∫ ω, X ω ^ 2 + 2 * (X ω * Y ω) + Y ω ^ 2 ∂μ := by
          congr 1
          funext ω
          exact hp ω
    _ = _ := by
      have eAB :
          (∫ ω, X ω ^ 2 + 2 * (X ω * Y ω) + Y ω ^ 2 ∂μ) =
          (∫ ω, X ω ^ 2 + 2 * (X ω * Y ω) ∂μ) +
          (∫ ω, Y ω ^ 2 ∂μ) := by
        simpa only [Pi.add_apply] using integral_add hAB hY2
      have eA :
          (∫ ω, X ω ^ 2 + 2 * (X ω * Y ω) ∂μ) =
          (∫ ω, X ω ^ 2 ∂μ) +
          (∫ ω, 2 * (X ω * Y ω) ∂μ) := by
        simpa only [Pi.add_apply] using integral_add hX2 hB
      rw [eAB, eA]
      simp only [integral_const_mul, eXY, mul_zero, add_zero]
end SYK.Probability
