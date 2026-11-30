-- Prove2me | Definitions.hex_59.hex_59.Def_SourceProof_d951fb99df1ddb51ef23d8f8
-- name    : SourceProof_d951fb99df1ddb51ef23d8f8
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:07:12.188058+00:00
-- url     : https://prove2.me/theorems/595905fd-6f49-4436-838d-442407cf8209
-- title:
--   Source proof: inner Regular projective Family Content
-- statement:
--   This module preserves the source proof of inner Regular projective Family Content in the Kolmogorov Extension development. The pinned source is adapted to the target Mathlib revision; the compatibility transformation is recorded separately.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/MeasureTheory/Constructions/KolmogorovExtension.lean#L52-L65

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

@[expose] public section

namespace MeasureTheory
section P2MCompactCylinderHelper
open Set
variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

end P2MCompactCylinderHelper
end MeasureTheory

open Set

open scoped ENNReal Function

namespace MeasureTheory

variable {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ J : Finset ι, Measure (Π j : J, α j)}

section InnerRegular

variable [∀ i, TopologicalSpace (α i)] [∀ i, OpensMeasurableSpace (α i)]
  [∀ i, SecondCountableTopology (α i)] [∀ I, IsFiniteMeasure (P I)]


theorem _root_.Prove2MeSourceProof.h_d951fb99df1ddb51ef23d8f8 (hP : IsProjectiveMeasureFamily P)
    (hP_inner : ∀ J, (P J).InnerRegularWRT (fun s ↦ IsCompact s ∧ IsClosed s) MeasurableSet)
    {s : Set (Π i, α i)} (hs : s ∈ measurableCylinders α) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ K ∈ closedCompactCylinders α, K ⊆ s ∧ projectiveFamilyContent hP (s \ K) ≤ ε := by
  obtain ⟨J, A, hA, rfl⟩ := (mem_measurableCylinders s).mp hs
  obtain ⟨K, hKA, ⟨hK_compact, hK_closed⟩, hK⟩ := (hP_inner J).exists_subset_lt_add
    ⟨isCompact_empty, isClosed_empty⟩ hA (measure_ne_top _ _) hε.ne'
  refine ⟨cylinder J K, cylinder_mem_closedCompactCylinders _ _ hK_closed hK_compact,
    preimage_mono hKA, ?_⟩
  rw [sdiff_cylinder_same, projectiveFamilyContent_cylinder _ (hA.diff hK_closed.measurableSet)]
  exact (measure_sdiff_lt_of_lt_add hK_closed.nullMeasurableSet hKA (measure_ne_top _ _) hK).le
end InnerRegular

section CompletelyPseudoMetrizable

variable [∀ i, TopologicalSpace (α i)] [∀ i, SecondCountableTopology (α i)]
  [∀ i, TopologicalSpace.IsCompletelyPseudoMetrizableSpace (α i)] [∀ i, BorelSpace (α i)]
  [∀ I, IsFiniteMeasure (P I)]

end CompletelyPseudoMetrizable

end MeasureTheory


