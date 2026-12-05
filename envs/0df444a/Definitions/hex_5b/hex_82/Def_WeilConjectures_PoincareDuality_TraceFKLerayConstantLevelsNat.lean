-- Prove2me | Definitions.hex_5b.hex_82.Def_WeilConjectures_PoincareDuality_TraceFKLerayConstantLevelsNat
-- name    : WeilConjectures_PoincareDuality_TraceFKLerayConstantLevelsNat
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T10:27:00.722447+00:00
-- url     : https://prove2.me/theorems/5b82f60a-c823-507e-a82f-d54d097f9cbf
-- title:
--   Compactly supported higher direct images as a functor
-- statement:
--   `derivedShriekHigher j p m`: $G\mapsto H^m(Rp_*j_!G[0])$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a6.hex_16.Def_WeilConjectures_PoincareDuality_TraceFKLerayConstantLevelData
import Definitions.hex_28.hex_44.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveEdgeNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compactly supported higher direct images as a functor -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale


namespace WeilConjectures.PoincareDuality.TraceFK

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
local instance shriekFiniteLimitsLerayConstantNat {X Y : Scheme.{0}} (j : X ⟶ Y)
    [IsOpenImmersion j] : PreservesFiniteLimits (shriek j) :=
  RfShriek.preservesFiniteLimits_shriek j

/-- `G ↦ H^m(Rp_* j_! G[0])`. -/
abbrev derivedShriekHigher {X P S : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S)
    (m : ℤ) :=
  DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf X) 0 ⋙
    lerayShriekAb j p ⋙ DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) m

end WeilConjectures.PoincareDuality.TraceFK


