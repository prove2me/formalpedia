-- Prove2me | Definitions.hex_f0.hex_9d.Def_Young_Carleson_MeasureTheory_Measure_Haar_Unique
-- name    : Young_Carleson_MeasureTheory_Measure_Haar_Unique
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:25:08.06491+00:00
-- url     : https://prove2.me/theorems/f09df08f-122e-55a5-8f0c-ec48cf67a6c8
-- title:
--   Carleson project: MeasureTheory.Measure.Haar.Unique
-- statement:
--   Definitions and instances from the Carleson formalisation project (https://github.com/fpvandoorn/carleson, Apache 2.0, commit d72f761), file `MeasureTheory.Measure.Haar.Unique`, vendored as a dependency of Young's convolution inequality.
--
--   This bundle declares:
--
--   - `MeasureTheory.Measure.IsAddHaarMeasure.isNegInvariant_of_isAddRightInvariant`: Any regular bi-invariant Haar measure is invariant under inversion.
--   - `MeasureTheory.Measure.IsHaarMeasure.isInvInvariant_of_regular'`: Any regular Haar measure is invariant under inversion in an abelian group.
-- source:
--   https://github.com/fpvandoorn/carleson/blob/d72f76109042c94be86fae41b6bea9c7ebeda70d/Carleson/ToMathlib/MeasureTheory/Measure/Haar/Unique.lean

import Mathlib.MeasureTheory.Measure.Haar.Unique

section

open MeasureTheory Measure
open scoped ENNReal

-- Upstreaming status: ready to be PRed, perhaps after golfing the proof a bit

variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

namespace MeasureTheory.Measure

-- This is a generalization of `IsHaarMeasure.isInvInvariant_of_regular`, using the same proof.
-- Now `IsHaarMeasure.isInvInvariant_of_regular` can be proven as a special case.
/-- Any regular bi-invariant Haar measure is invariant under inversion. -/
@[to_additive /-- Any regular bi-invariant additive Haar measure is invariant under negation. -/]
instance (priority := 100) IsHaarMeasure.isInvInvariant_of_isMulRightInvariant (μ : Measure G)
    [μ.IsHaarMeasure] [LocallyCompactSpace G] [μ.IsMulRightInvariant] [μ.Regular] :
    IsInvInvariant μ := by
  constructor
  let c : ℝ≥0∞ := haarScalarFactor μ.inv μ
  have hc : μ.inv = c • μ := isMulLeftInvariant_eq_smul_of_regular μ.inv μ
  have : map Inv.inv (map Inv.inv μ) = c ^ 2 • μ := by
    rw [← inv_def μ, hc, Measure.map_smul, ← inv_def μ, hc, smul_smul, pow_two]
  have μeq : μ = c ^ 2 • μ := by
    simpa [map_map continuous_inv.measurable continuous_inv.measurable] using this
  have K : TopologicalSpace.PositiveCompacts G := Classical.arbitrary _
  have : c ^ 2 * μ K = 1 ^ 2 * μ K := by
    conv_rhs => rw [μeq]
    simp
  have : c ^ 2 = 1 ^ 2 :=
    (ENNReal.mul_left_inj (measure_pos_of_nonempty_interior _ K.interior_nonempty).ne'
      K.isCompact.measure_lt_top.ne).1 this
  have : c = 1 := (ENNReal.pow_right_strictMono two_ne_zero).injective this
  rw [hc, this, one_smul]

section CommGroup

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]

-- This is the new proof of `IsHaarMeasure.isInvInvariant_of_regular`; the prime is only used on
-- the name temporarily to avoid a collision.
/-- Any regular Haar measure is invariant under inversion in an abelian group. -/
@[to_additive /-- Any regular additive Haar measure is invariant under negation
  in an abelian group. -/]
instance (priority := 100) IsHaarMeasure.isInvInvariant_of_regular'
    [LocallyCompactSpace G] [μ.Regular] : μ.IsInvInvariant :=
  IsHaarMeasure.isInvInvariant_of_isMulRightInvariant μ

end CommGroup

end MeasureTheory.Measure


