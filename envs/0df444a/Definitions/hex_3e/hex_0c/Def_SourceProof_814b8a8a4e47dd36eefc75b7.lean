-- Prove2me | Definitions.hex_3e.hex_0c.Def_SourceProof_814b8a8a4e47dd36eefc75b7
-- name    : SourceProof_814b8a8a4e47dd36eefc75b7
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:56:41.329591+00:00
-- url     : https://prove2.me/theorems/3e0cdb1f-609d-549a-87bd-001ec507523b
-- title:
--   Source proof: measurable Space eq i Sup comap eval
-- statement:
--   This module preserves the source proof of measurable Space eq i Sup comap eval in the Continuous Map development. The pinned source is adapted to the target Mathlib revision; the compatibility transformation is recorded separately.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/MeasureTheory/Constructions/BorelSpace/ContinuousMap.lean#L149-L151

import Definitions.hex_93.hex_63.Def_BrownianMotion_P2MCompat_Mathlib_MeasureTheory_Constructions_BorelSpace_ContinuousMap_F000
import Definitions.hex_4d.hex_09.Def_SourceProof_bada25315c56e3af552daab0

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

variable [SecondCountableTopology X] [SecondCountableTopology Y]
  [LocallyCompactSpace X] [RegularSpace Y]

namespace ContinuousMap

variable [mY : MeasurableSpace Y] [BorelSpace Y]

theorem _root_.Prove2MeSourceProof.h_814b8a8a4e47dd36eefc75b7 :
    measurableSpace = ⨆ a : X, mY.comap fun b ↦ b a := by
  simp_rw [BorelSpace.measurable_eq, _root_.Prove2MeSourceProof.h_bada25315c56e3af552daab0]
end ContinuousMap

namespace MeasurableEquiv

variable [MeasurableSpace Y] [BorelSpace Y]

end MeasurableEquiv


