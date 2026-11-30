-- Prove2me | Definitions.hex_46.hex_35.Def_SourceProof_480ab2d7b96c6cd59907ec88
-- name    : SourceProof_480ab2d7b96c6cd59907ec88
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:44:23.017394+00:00
-- url     : https://prove2.me/theorems/46350206-2b0a-441c-be57-894845f7fa44
-- title:
--   Source proof: is Sigma Subadditive projective Family Content of inner Regular
-- statement:
--   This module preserves the source proof of is Sigma Subadditive projective Family Content of inner Regular in the Kolmogorov Extension development. The pinned source is adapted to the target Mathlib revision; the compatibility transformation is recorded separately.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/MeasureTheory/Constructions/KolmogorovExtension.lean#L81-L88

import Definitions.hex_d1.hex_0f.Def_SourceProof_09339f59e925381edebf6d36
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


theorem _root_.Prove2MeSourceProof.h_480ab2d7b96c6cd59907ec88
    (hP : IsProjectiveMeasureFamily P)
    (hP_inner : ∀ J, (P J).InnerRegularWRT (fun s ↦ IsCompact s ∧ IsClosed s) MeasurableSet) :
    (projectiveFamilyContent hP).IsSigmaSubadditive :=
  isSigmaSubadditive_of_addContent_iUnion_eq_tsum isSetRing_measurableCylinders
    (_root_.Prove2MeSourceProof.h_09339f59e925381edebf6d36 hP hP_inner)
end InnerRegular

section CompletelyPseudoMetrizable

variable [∀ i, TopologicalSpace (α i)] [∀ i, SecondCountableTopology (α i)]
  [∀ i, TopologicalSpace.IsCompletelyPseudoMetrizableSpace (α i)] [∀ i, BorelSpace (α i)]
  [∀ I, IsFiniteMeasure (P I)]

end CompletelyPseudoMetrizable

end MeasureTheory


