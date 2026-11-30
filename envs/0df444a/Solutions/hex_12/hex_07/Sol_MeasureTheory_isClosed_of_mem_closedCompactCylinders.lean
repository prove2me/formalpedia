-- Prove2me | solution 1 for MeasureTheory.isClosed_of_mem_closedCompactCylinders
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:11:59.637998+00:00
-- url     : https://prove2.me/submissions/6d6171e4-c62a-40d0-86d4-351fac62e4e7

import Definitions.hex_d7.hex_4d.Def_SourceProof_0bae121aa83deed3345f55fa
import Mathlib.MeasureTheory.Constructions.ClosedCompactCylinders
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Measure.AddContent
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.Topology.Compactness.CompactSystem
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Peter Pfaffelhuber
-/

/-!
# Kolmogorov extension theorem

Given a projective family of finite measures `P J` on the finite products `Π j : J, α j`, we
construct its projective limit, a measure on `Π i, α i`, when the spaces `α i` are
second-countable and completely pseudo-metrizable (for example Polish spaces).

## Main definitions

* `projectiveLimit P hP`: the projective limit of a projective family of finite measures.

## Main statements

* `projectiveFamilyContent_iUnion_eq_tsum_of_innerRegular`: the content `projectiveFamilyContent hP`
  is σ-additive if the measures `P J` are inner regular with respect to compact closed sets.
* `isProjectiveLimit_projectiveLimit`: **Kolmogorov extension theorem**, `projectiveLimit P hP` is
  the projective limit of `P`.
-/


open MeasureTheory

open Set
variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

theorem solution {t : Set (Π i, X i)}
    (ht : t ∈ closedCompactCylinders X) : IsClosed t := by
  first
  | exact Prove2MeSourceProof.h_0bae121aa83deed3345f55fa
  | apply Prove2MeSourceProof.h_0bae121aa83deed3345f55fa <;> assumption
