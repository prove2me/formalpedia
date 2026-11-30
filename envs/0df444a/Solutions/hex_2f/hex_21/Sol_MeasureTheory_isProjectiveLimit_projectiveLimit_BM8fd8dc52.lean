-- Prove2me | solution 1 for MeasureTheory.isProjectiveLimit_projectiveLimit_BM8fd8dc52
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:15:41.471639+00:00
-- url     : https://prove2.me/submissions/a8b3eb25-b57f-4836-a3f7-2b89910f883e

import Definitions.hex_43.hex_a0.Def_SourceProof_f3bc758975e5f4bff03d6c2a_BM8fd8dc52
import Definitions.hex_8e.hex_91.Def_BrownianMotion_P2MCompat_Mathlib_MeasureTheory_Constructions_KolmogorovExtension_F000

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


namespace MeasureTheory
section P2MCompactCylinderHelper
open Set
variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

end P2MCompactCylinderHelper
end MeasureTheory

open Set

open scoped ENNReal Function

open MeasureTheory

variable {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ J : Finset ι, Measure (Π j : J, α j)}

section InnerRegular

variable [∀ i, TopologicalSpace (α i)] [∀ i, OpensMeasurableSpace (α i)]
  [∀ i, SecondCountableTopology (α i)] [∀ I, IsFiniteMeasure (P I)]

end InnerRegular



variable [∀ i, TopologicalSpace (α i)] [∀ i, SecondCountableTopology (α i)]
  [∀ i, TopologicalSpace.IsCompletelyPseudoMetrizableSpace (α i)] [∀ i, BorelSpace (α i)]
  [∀ I, IsFiniteMeasure (P I)]


theorem solution (hP : IsProjectiveMeasureFamily P) :
    IsProjectiveLimit (projectiveLimit P hP) P := by
  first
  | exact Prove2MeSourceProof.h_f3bc758975e5f4bff03d6c2a
  | apply Prove2MeSourceProof.h_f3bc758975e5f4bff03d6c2a <;> assumption
