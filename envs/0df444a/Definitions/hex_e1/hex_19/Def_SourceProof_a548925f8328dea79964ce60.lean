-- Prove2me | Definitions.hex_e1.hex_19.Def_SourceProof_a548925f8328dea79964ce60
-- name    : SourceProof_a548925f8328dea79964ce60
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:56:29.752818+00:00
-- url     : https://prove2.me/theorems/e1197cac-09a0-4fb6-89db-567f38a5bdbc
-- title:
--   Source proof: i Sup comap le borel
-- statement:
--   This module preserves the source proof of i Sup comap le borel in the Continuous Map development. The pinned source is adapted to the target Mathlib revision; the compatibility transformation is recorded separately.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/MeasureTheory/Constructions/BorelSpace/ContinuousMap.lean#L60-L66

import Definitions.hex_f7.hex_d4.Def_SourceProof_86cabae6d29763b01c45f521
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-
Copyright (c) 2025 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion, Rémy Degenne
-/

/-!
# A measurable space structure on the type of continuous maps

In this file we endow the type `C(X, Y)` of continuous maps from `X` to `Y` with the Borel
sigma-algebra coming from the compact-open topology. We show that, under some assumptions on
`X` and `Y`, this is equal to the restriction of the product sigma-algebra over `X → Y`. This
means that a function `g : Z → C(X, Y)` is measurable if and only if, for all `x : X`,
`z ↦ g z x` is measurable. We then use this to build a measurable equivalence between
`{f : X → Y // Continuous f}` and `C(X, Y)`.

## Main definition

* `MeasurableEquiv.continuousMapToFun X Y`: A measurable equivalence between
  `C(X, Y)` and `{f : X → Y // Continuous f}`.

## Main statements

* `borel_eq_iSup_comap_eval`: The sigma-algebra over `C(X, Y)` is the coarsest that makes
  the maps `f ↦ f x` measurable for all `x : X`.
* `measurable_iff_eval`: A function `g : Z → C(X, Y)` is measurable if and only if,
  for all `x : X`, `z ↦ g z x` is measurable.

## References

* <https://math.stackexchange.com/questions/4789531/when-does-the-borel-sigma-algebra-of-compact-convergence-coincide-with-the-pr>

## Tags

continuous map, sigma-algebra
-/

@[expose] public section

section P2MDirectedCover
open Set
variable {X : Type*} [TopologicalSpace X] {s : Set X}

end P2MDirectedCover

namespace TopologicalSpace
section P2MContinuousMapHelpers
open Set
variable {α : Type*} [TopologicalSpace α] {B : Set (Set α)}

end P2MContinuousMapHelpers
end TopologicalSpace

open MeasurableSpace TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

namespace ContinuousMap

theorem _root_.Prove2MeSourceProof.h_a548925f8328dea79964ce60 :
    ⨆ x : X, (borel Y).comap (fun f ↦ f x) ≤ borel C(X, Y) := by
  borelize Y
  simp_rw [iSup_le_iff, ← measurable_iff_comap_le]
  exact _root_.Prove2MeSourceProof.h_86cabae6d29763b01c45f521
end ContinuousMap

variable [SecondCountableTopology X] [SecondCountableTopology Y]
  [LocallyCompactSpace X] [RegularSpace Y]

namespace ContinuousMap

variable [mY : MeasurableSpace Y] [BorelSpace Y]

end ContinuousMap

namespace MeasurableEquiv

variable [MeasurableSpace Y] [BorelSpace Y]

end MeasurableEquiv


