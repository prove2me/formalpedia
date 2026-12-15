-- Prove2me | solution 1 for Young.eLpNorm_convolution_count_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:40:51.520073+00:00
-- url     : https://prove2.me/submissions/17793b2b-7c60-4d0b-991b-d76b24f15e14

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.

Young's convolution inequality, in the forms used in this repository.

The proof is the Carleson project's (`Young/Carleson/`, copied verbatim apart from the module
prefix; Apache 2.0, © the Carleson project authors). This file restates it for scalar-valued
functions and proves the discrete case on a countable discrete group with counting measure
(for instance `ℤ` or `ZMod q`), where convolution is the sum `∑ y, f y * g (x - y)`.
-/
import Definitions.hex_39.hex_02.Def_Young_Carleson_Data_ENNReal
import Definitions.hex_01.hex_e8.Def_Young_Carleson_ENorm
import Definitions.hex_bd.hex_83.Def_Young_Carleson_MeasureTheory_Integral_Periodic
import Definitions.hex_f0.hex_9d.Def_Young_Carleson_MeasureTheory_Measure_Haar_Unique
import Definitions.hex_e8.hex_98.Def_Young_Carleson_Misc
import Definitions.hex_ad.hex_fe.Def_Young_Convolution
import Theorems.hex_76.hex_83.Thm_Young_eLpNorm_convolution_le
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Analysis.Fourier.AddCircle

open MeasureTheory ENNReal
open scoped Convolution

namespace Young

variable {𝕜 : Type*} [RCLike 𝕜]
  {G : Type*} [MeasurableSpace G] [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
  {μ : Measure G} [μ.IsAddHaarMeasure] [μ.IsAddRightInvariant]









end Young



open MeasureTheory ENNReal
open scoped Convolution
open Young
variable {𝕜 : Type*} [RCLike 𝕜]
  {G : Type*} [MeasurableSpace G] [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
  {μ : Measure G} [μ.IsAddHaarMeasure] [μ.IsAddRightInvariant]

/-- **Young's convolution inequality, discrete form**: on a countable discrete additive group
with counting measure (for instance `ℤ`, `ℤⁿ` or `ZMod q`), with `1 ≤ p, q, r` and
`1/p + 1/q = 1/r + 1`, the `ℓ^r` norm of `x ↦ ∑ y, f y * g (x - y)` is at most
`‖f‖_{ℓ^p} ‖g‖_{ℓ^q}`. -/
theorem solution {H : Type*} [MeasurableSpace H] [AddGroup H]
    [TopologicalSpace H] [DiscreteTopology H] [Countable H] [MeasurableSingletonClass H]
    [BorelSpace H] {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹ + 1) (f g : H → 𝕜) :
    eLpNorm (f ⋆[ContinuousLinearMap.mul 𝕜 𝕜, Measure.count] g) r Measure.count ≤
      eLpNorm f p Measure.count * eLpNorm g q Measure.count :=
  eLpNorm_convolution_le hp hq hr hpqr
    (measurable_of_countable f).aestronglyMeasurable (measurable_of_countable g).aestronglyMeasurable
