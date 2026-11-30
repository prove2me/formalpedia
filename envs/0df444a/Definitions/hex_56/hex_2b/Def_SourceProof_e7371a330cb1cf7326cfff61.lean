-- Prove2me | Definitions.hex_56.hex_2b.Def_SourceProof_e7371a330cb1cf7326cfff61
-- name    : SourceProof_e7371a330cb1cf7326cfff61
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:16:59.471514+00:00
-- url     : https://prove2.me/theorems/562bae2f-517f-4b9c-919b-096acc68613e
-- title:
--   Source proof: elim directed On cover
-- statement:
--   This module preserves the source proof of elim directed On cover in the Continuous Map development. The pinned source is adapted to the target Mathlib revision; the compatibility transformation is recorded separately.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/Topology/Compactness/Compact.lean#L200-L205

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
namespace IsCompact
theorem _root_.Prove2MeSourceProof.h_e7371a330cb1cf7326cfff61 (hs : IsCompact s) (U : Set (Set X))
    (hUo : ∀ u ∈ U, IsOpen u) (hsU : s ⊆ ⋃₀ U) (hdU : DirectedOn (· ⊆ ·) U) (hU : U.Nonempty) :
    ∃ u ∈ U, s ⊆ u := by
  have : Nonempty U := hU.coe_sort
  convert hs.elim_directed_cover _ (by simpa) (by rwa [← sUnion_eq_iUnion]) hdU.directed_val
  simp
end IsCompact

end P2MDirectedCover

namespace TopologicalSpace
section P2MContinuousMapHelpers
open Set
variable {α : Type*} [TopologicalSpace α] {B : Set (Set α)}

end P2MContinuousMapHelpers
end TopologicalSpace

open MeasurableSpace TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

variable [SecondCountableTopology X] [SecondCountableTopology Y]
  [LocallyCompactSpace X] [RegularSpace Y]

namespace ContinuousMap

variable [mY : MeasurableSpace Y] [BorelSpace Y]

end ContinuousMap

namespace MeasurableEquiv

variable [MeasurableSpace Y] [BorelSpace Y]

end MeasurableEquiv


