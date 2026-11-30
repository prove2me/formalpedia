-- Prove2me | Definitions.hex_d1.hex_0f.Def_SourceProof_09339f59e925381edebf6d36
-- name    : SourceProof_09339f59e925381edebf6d36
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:28:29.287474+00:00
-- url     : https://prove2.me/theorems/d10f33fb-8e94-421f-a150-b23e2d6e96b2
-- title:
--   Source proof: projective Family Content i Union eq tsum of inner Regular
-- statement:
--   This module preserves the source proof of projective Family Content i Union eq tsum of inner Regular in the Kolmogorov Extension development. The pinned source is adapted to the target Mathlib revision; the compatibility transformation is recorded separately.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/MeasureTheory/Constructions/KolmogorovExtension.lean#L67-L79

import Definitions.hex_ae.hex_2a.Def_SourceProof_6aebf038c4865bf4438737fd
import Definitions.hex_c8.hex_98.Def_SourceProof_ca162e55bd243790f6531037
import Definitions.hex_59.hex_59.Def_SourceProof_d951fb99df1ddb51ef23d8f8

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


theorem _root_.Prove2MeSourceProof.h_09339f59e925381edebf6d36 (hP : IsProjectiveMeasureFamily P)
    (hP_inner : ∀ J, (P J).InnerRegularWRT (fun s ↦ IsCompact s ∧ IsClosed s) MeasurableSet)
    ⦃f : ℕ → Set (Π i, α i)⦄ (hf : ∀ i, f i ∈ measurableCylinders α)
    (hf_Union : (⋃ i, f i) ∈ measurableCylinders α)
    (h_disj : Pairwise (Disjoint on f)) :
    projectiveFamilyContent hP (⋃ i, f i) = ∑' i, projectiveFamilyContent hP (f i) :=
  _root_.Prove2MeSourceProof.h_6aebf038c4865bf4438737fd isSetRing_measurableCylinders
    (projectiveFamilyContent hP) (fun _ _ ↦ projectiveFamilyContent_ne_top hP)
    (_root_.Prove2MeSourceProof.h_ca162e55bd243790f6531037 α)
    (fun _ ↦ mem_measurableCylinders_of_mem_closedCompactCylinders)
    (fun _ ↦ _root_.Prove2MeSourceProof.h_d951fb99df1ddb51ef23d8f8 hP hP_inner) hf hf_Union h_disj
end InnerRegular

section CompletelyPseudoMetrizable

variable [∀ i, TopologicalSpace (α i)] [∀ i, SecondCountableTopology (α i)]
  [∀ i, TopologicalSpace.IsCompletelyPseudoMetrizableSpace (α i)] [∀ i, BorelSpace (α i)]
  [∀ I, IsFiniteMeasure (P I)]

end CompletelyPseudoMetrizable

end MeasureTheory


