-- Prove2me | Definitions.hex_ad.hex_fe.Def_Young_Convolution
-- name    : Young_Convolution
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:26:29.216757+00:00
-- url     : https://prove2.me/theorems/adfe17b5-41f4-5348-9de4-3e9c7693f7bd
-- title:
--   Young hybrid large sieve: Convolution definitions
-- statement:
--   Definitions for module `Convolution` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.isAddHaarMeasure_count`: Counting measure on a countable discrete group is an additive Haar measure.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Convolution.lean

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



/-- Counting measure on a countable discrete group is an additive Haar measure. -/
instance isAddHaarMeasure_count {H : Type*} [MeasurableSpace H] [AddGroup H] [TopologicalSpace H]
    [DiscreteTopology H] [BorelSpace H] :
    (Measure.count : Measure H).IsAddHaarMeasure where
  __ := (inferInstance : (Measure.count : Measure H).IsAddLeftInvariant)
  lt_top_of_isCompact K hK := by
    rw [Measure.count_apply_finite' hK.finite_of_discrete (hK.finite_of_discrete.measurableSet)]
    exact ENNReal.natCast_lt_top _
  open_pos U _ hU := by
    obtain ⟨x, hx⟩ := hU
    exact (Measure.count_ne_zero_iff.mpr ⟨x, hx⟩)





end Young


