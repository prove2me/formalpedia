-- Prove2me | Definitions.hex_b2.hex_20.Def_WeilConjectures_PoincareDuality_TraceFKLerayTopReadNat
-- name    : WeilConjectures_PoincareDuality_TraceFKLerayTopReadNat
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T09:57:22.924443+00:00
-- url     : https://prove2.me/theorems/b220a646-978a-57ed-ae36-90d453823acf
-- title:
--   Reading the top degree: setup
-- statement:
--   Preliminaries for reading top-degree compactly supported cohomology.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_35.hex_c8.Def_WeilConjectures_PoincareDuality_TraceFKDerivedSingleNat
import Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat
import Definitions.hex_88.hex_5d.Def_WeilConjectures_PoincareDuality_TraceFKLerayShriekAbCornerNat
import Definitions.hex_98.hex_30.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeTruncationNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Reading the top degree: setup -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)


namespace WeilConjectures.PoincareDuality.TraceFK

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
local instance preservesFiniteLimitsShriekLerayTopReadNat {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

set_option backward.isDefEq.respectTransparency.types false in
private lemma shriek_preserves_isLE {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    (L : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (e : ℤ) [L.IsLE e] :
    ((pullPlus (shriek j)).obj L).IsLE e := by
  let M := (pullPlus (shriek j)).obj L
  apply (M.isLE_ι_obj_iff e).1
  rw [DerivedCategory.isLE_iff]
  intro i hi
  exact ((shriek j).map_isZero (DerivedCategory.Plus.isZero_homology_of_isLE L e i hi)).of_iso
    ((exactPlusHomologyNatIso (shriek j) i).app L)

end WeilConjectures.PoincareDuality.TraceFK


