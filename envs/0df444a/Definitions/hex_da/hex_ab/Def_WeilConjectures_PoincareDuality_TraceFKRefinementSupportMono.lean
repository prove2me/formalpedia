-- Prove2me | Definitions.hex_da.hex_ab.Def_WeilConjectures_PoincareDuality_TraceFKRefinementSupportMono
-- name    : WeilConjectures_PoincareDuality_TraceFKRefinementSupportMono
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:38:35.594875+00:00
-- url     : https://prove2.me/theorems/daab6c95-6691-578a-8d13-529002027fc6
-- title:
--   Augmentation of constant sheaves with supports
-- statement:
--   `constSupportAug`: $j_!A\to A$ for an open immersion $j$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_78.hex_5c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalc

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Augmentation of constant sheaves with supports -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

/-- The augmentation `j_! A ⟶ A` for an open immersion `j`. -/
def constSupportAug {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (A : Ab.{1}) :
    (shriek j).obj (const U A) ⟶ const X A :=
  (shriek j).map ((constIso j A).inv ≫ (restrIsoPullback j).inv.app (const X A)) ≫
    (shriekAdj j).counit.app (const X A)

end WeilConjectures.PoincareDuality.TraceFK


