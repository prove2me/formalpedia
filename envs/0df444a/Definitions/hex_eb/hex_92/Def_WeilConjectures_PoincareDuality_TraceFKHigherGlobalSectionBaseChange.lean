-- Prove2me | Definitions.hex_eb.hex_92.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionBaseChange
-- name    : WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionBaseChange
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:18:36.898997+00:00
-- url     : https://prove2.me/theorems/eb927a25-16b7-545b-8f78-b3b8448ee61a
-- title:
--   Global sections of higher direct images: setup
-- statement:
--   Preliminaries for base change of global sections of higher direct images.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c9.hex_72.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionTerminal
import Definitions.hex_7f.hex_eb.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineTraceMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections of higher direct images: setup -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
open WeilConjectures.HigherDirectImage.Curve (bcTopIsTerminal)

namespace WeilConjectures.PoincareDuality.TraceFK

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X}
  {f' : Y' ⟶ X'} {g' : Y' ⟶ Y} (h : IsPullback g' f' f g)

set_option backward.isDefEq.respectTransparency.types false in
private theorem higherGlobalSection_tZ {Z W : Scheme.{0}} (p : W ⟶ Z) (q : ℕ)
    {F : SmallEtaleAbelianSheaf W}
    (x : Ext (freeSheaf (smallEtaleSiteTopology W) (topEtale W)) F q) :
    higherGlobalSection p q x =
      (toHigherDirectImage p q F).app (op (topEtale Z))
        ((Ext.mk₀ ((freeSheafFunctor (smallEtaleSiteTopology W)).map (inv (tZ p)))).comp x (zero_add q)) := by
  have h' : ((bcTopIsTerminal p).uniqueUpToIso (termIsTerminal W)).hom = inv (tZ p) :=
    (termIsTerminal W).hom_ext _ _
  change (toHigherDirectImage p q F).app (op (topEtale Z))
    ((Ext.mk₀ ((freeSheafFunctor (smallEtaleSiteTopology W)).map
      ((bcTopIsTerminal p).uniqueUpToIso (termIsTerminal W)).hom)).comp x (zero_add q)) = _
  rw [h']

end WeilConjectures.PoincareDuality.TraceFK


